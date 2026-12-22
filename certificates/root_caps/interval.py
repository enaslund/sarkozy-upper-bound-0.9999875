"""Rigorous interval arithmetic built on the standard-library ``decimal`` module.

Why this is rigorous
--------------------
Every interval is a pair of Decimal numbers ``lo <= hi`` that is guaranteed to
contain the exact real number it represents.  Each elementary operation is
evaluated on endpoints in a private ``decimal.Context`` with precision ``PREC``
and rounding ROUND_HALF_EVEN:

* ``+ - * /`` are correctly rounded by the General Decimal Arithmetic
  specification implemented by ``decimal`` (the exact result of the operation
  on the exact operands, rounded once to ``PREC`` digits);
* ``exp``, ``ln`` and ``sqrt`` are documented by Python to be correctly rounded
  ("The function always uses the ROUND_HALF_EVEN mode and the result is
  correctly rounded").

A correctly rounded result ``r`` of an exact real value ``f`` satisfies
``|r - f| <= ulp/2`` for the spacing of representable numbers adjacent to
``r`` on the side of ``f``.  Hence ``next_minus(r) <= f <= next_plus(r)``.  (At a
power of ten the spacing below ``r`` is ten times smaller than above, but the
half-ulp error is measured in the spacing of the decade containing ``f``, so one
step outward still suffices on both sides.)  We apply this *one-ulp outward
rounding* whenever the context signals ``Inexact``; when the operation is exact
the endpoint is kept.  Monotone functions (exp, ln, sqrt) are applied to the two
endpoints; products and quotients take the minimum/maximum of the four
outward-rounded endpoint combinations.  By induction over the expression tree
every computed interval contains the exact value.

``self_test`` cross-checks the library against exact rational enclosures (Taylor
series with explicit remainder, integer square roots) as a defence in depth.
"""
from decimal import Decimal, Context, ROUND_HALF_EVEN, Inexact
from fractions import Fraction
import math

PREC = 140
CTX = Context(prec=PREC, rounding=ROUND_HALF_EVEN, Emax=10**8, Emin=-10**8, traps=[])


def _round(fn):
    CTX.clear_flags()
    r = fn()
    return r, bool(CTX.flags[Inexact])


def _down(r, inexact):
    return CTX.next_minus(r) if inexact else r


def _up(r, inexact):
    return CTX.next_plus(r) if inexact else r


def _dec_from_int(n):
    r, ix = _round(lambda: CTX.plus(Decimal(n)))
    return _down(r, ix), _up(r, ix)


class Iv:
    """Closed interval [lo, hi] with Decimal endpoints."""
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi=None):
        if hi is None:
            hi = lo
        if not lo <= hi:
            raise ValueError("empty interval")
        self.lo = lo
        self.hi = hi

    # ---------------------------------------------------------------- constructors
    @staticmethod
    def of(x):
        """Enclosure of an exact int, Fraction or Iv."""
        if isinstance(x, Iv):
            return x
        if isinstance(x, bool):
            x = int(x)
        if isinstance(x, int):
            lo, hi = _dec_from_int(x)
            return Iv(lo, hi)
        if isinstance(x, Fraction):
            if x.denominator == 1:
                return Iv.of(x.numerator)
            n, d = Decimal(x.numerator), Decimal(x.denominator)
            r, ix = _round(lambda: CTX.divide(n, d))
            return Iv(_down(r, ix), _up(r, ix))
        if hasattr(x, "to_iv"):
            return x.to_iv()
        raise TypeError("Iv.of: unsupported type %r (floats are not allowed)" % type(x))

    # ---------------------------------------------------------------- arithmetic
    def __add__(self, o):
        o = Iv.of(o)
        a, ia = _round(lambda: CTX.add(self.lo, o.lo))
        b, ib = _round(lambda: CTX.add(self.hi, o.hi))
        return Iv(_down(a, ia), _up(b, ib))

    __radd__ = __add__

    def __neg__(self):
        # copy_negate is exact; the unary minus operator of Decimal would round to the *default* context.
        return Iv(self.hi.copy_negate(), self.lo.copy_negate())

    def __sub__(self, o):
        return self + (-Iv.of(o))

    def __rsub__(self, o):
        return Iv.of(o) + (-self)

    def __mul__(self, o):
        o = Iv.of(o)
        los, his = [], []
        for x in (self.lo, self.hi):
            for y in (o.lo, o.hi):
                r, ix = _round(lambda: CTX.multiply(x, y))
                los.append(_down(r, ix))
                his.append(_up(r, ix))
        return Iv(min(los), max(his))

    __rmul__ = __mul__

    def __truediv__(self, o):
        o = Iv.of(o)
        if o.lo <= 0 <= o.hi:
            raise ZeroDivisionError("interval division by an interval containing 0")
        los, his = [], []
        for x in (self.lo, self.hi):
            for y in (o.lo, o.hi):
                r, ix = _round(lambda: CTX.divide(x, y))
                los.append(_down(r, ix))
                his.append(_up(r, ix))
        return Iv(min(los), max(his))

    def __rtruediv__(self, o):
        return Iv.of(o) / self

    def __pow__(self, n):
        if not isinstance(n, int) or n < 0:
            raise ValueError("only nonnegative integer powers; use exp/ln otherwise")
        if self.lo < 0:
            raise ValueError("integer power of a possibly negative interval not needed")
        out = Iv.of(1)
        base = self
        while n:
            if n & 1:
                out = out * base
            base = base * base
            n >>= 1
        return out

    # ---------------------------------------------------------------- functions
    def sqrt(self):
        if self.lo < 0:
            raise ValueError("sqrt of negative interval")
        a, ia = _round(lambda: CTX.sqrt(self.lo))
        b, ib = _round(lambda: CTX.sqrt(self.hi))
        return Iv(max(Decimal(0), _down(a, ia)), _up(b, ib))

    def exp(self):
        a, ia = _round(lambda: CTX.exp(self.lo))
        b, ib = _round(lambda: CTX.exp(self.hi))
        return Iv(max(Decimal(0), _down(a, ia)), _up(b, ib))

    def ln(self):
        if self.lo <= 0:
            raise ValueError("ln of nonpositive interval")
        a, ia = _round(lambda: CTX.ln(self.lo))
        b, ib = _round(lambda: CTX.ln(self.hi))
        return Iv(_down(a, ia), _up(b, ib))

    def sinh(self):
        return (self.exp() - (-self).exp()) / 2

    def rpow(self, y):
        """self**y = exp(y ln self) for self > 0 and real (interval) y."""
        return (Iv.of(y) * self.ln()).exp()

    # ---------------------------------------------------------------- comparisons
    def lt(self, o):
        """Certainly self < o."""
        return self.hi < Iv.of(o).lo

    def gt(self, o):
        return self.lo > Iv.of(o).hi

    def contains(self, x):
        x = Iv.of(x)
        return self.lo <= x.lo and x.hi <= self.hi

    def width(self):
        return self.hi - self.lo

    # ---------------------------------------------------------------- output
    def mid_str(self, digits=40):
        with_ctx = Context(prec=digits)
        m = with_ctx.divide(with_ctx.add(self.lo, self.hi), Decimal(2))
        return str(m)

    def json(self, digits=60):
        return {"lo": _fmt_down(self.lo, digits),
                "hi": _fmt_up(self.hi, digits)}

    def exact_endpoints(self):
        return Fraction(self.lo), Fraction(self.hi)

    def __repr__(self):
        return "Iv[%s, %s]" % (_fmt_down(self.lo, 30), _fmt_up(self.hi, 30))


def _fmt_down(x, digits):
    from decimal import ROUND_FLOOR
    return str(Context(prec=digits, rounding=ROUND_FLOOR).plus(x))


def _fmt_up(x, digits):
    from decimal import ROUND_CEILING
    return str(Context(prec=digits, rounding=ROUND_CEILING).plus(x))


def iv(x):
    return Iv.of(x)


def minimum(values):
    """Enclose the minimum, including when candidate intervals overlap."""
    values = tuple(values)
    return Iv(min(x.lo for x in values), min(x.hi for x in values))


def maximum(values):
    """Enclose the maximum, including when candidate intervals overlap."""
    values = tuple(values)
    return Iv(max(x.lo for x in values), max(x.hi for x in values))


# ----------------------------------------------------------------------- self test
def _exp_rational_bounds(x, terms=200):
    """Exact rational lower/upper bounds for exp(x), x a Fraction with |x| <= 8."""
    if x < 0:
        lo, hi = _exp_rational_bounds(-x, terms)
        return 1 / hi, 1 / lo
    s = Fraction(0)
    t = Fraction(1)
    for k in range(terms):
        s += t
        t = t * x / (k + 1)
    # remainder for x >= 0: t * (1 / (1 - x/(terms+1))) bounds the tail
    rem = t / (1 - x / (terms + 1))
    return s, s + rem


def self_test():
    """Compare decimal-based enclosures with exact rational enclosures."""
    report = []
    ok = True
    for x in [Fraction(1), Fraction(-3, 7), Fraction(5, 2), Fraction(-6), Fraction(1, 10**9)]:
        lo, hi = _exp_rational_bounds(x)
        e = Iv.of(x).exp()
        good = Fraction(e.lo) <= lo and hi <= Fraction(e.hi)
        ok &= good
        report.append(("exp", str(x), good))
    for x in [Fraction(2), Fraction(10, 3), Fraction(1, 7), Fraction(100)]:
        l = Iv.of(x).ln()
        # exp(l.lo) <= x <= exp(l.hi), with exact rational enclosures of exp
        good = _exp_rational_bounds(Fraction(l.lo))[1] <= x <= _exp_rational_bounds(Fraction(l.hi))[0]
        ok &= good
        report.append(("ln", str(x), good))
    # ln 2 = 2 atanh(1/3) = sum 2/((2k+1) 3^(2k+1)); tail <= first omitted term * 9/8
    s = Fraction(0)
    for k in range(150):
        s += Fraction(2, (2 * k + 1) * 3 ** (2 * k + 1))
    tail = Fraction(2, (2 * 150 + 1) * 3 ** (2 * 150 + 1)) * Fraction(9, 8)
    l2 = Iv.of(2).ln()
    good = Fraction(l2.lo) <= s and s + tail <= Fraction(l2.hi)
    ok &= good
    report.append(("ln2-series", "atanh", good))
    for n in [2, 3, 2**65, 3 * 2**256, 10**40 + 7]:
        sq = Iv.of(n).sqrt()
        good = Fraction(sq.lo) ** 2 <= n <= Fraction(sq.hi) ** 2
        ok &= good
        report.append(("sqrt", str(n)[:20], good))
    # negation and subtraction must not lose precision (regression test: Decimal's unary minus rounds)
    x = 1 - Iv.of(Fraction(1, 3))
    good = x.contains(Fraction(2, 3)) and x.width() < Decimal(10) ** (-PREC + 3)
    ok &= good
    report.append(("1-1/3 width", "2/3", good))
    e7 = Iv.of(7).ln().exp()
    good = e7.contains(7)
    ok &= good
    report.append(("exp(ln 7)", "7", good))
    return ok, report
