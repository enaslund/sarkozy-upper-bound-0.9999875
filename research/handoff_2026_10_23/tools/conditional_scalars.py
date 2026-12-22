"""Directed interval arithmetic for the conductor and density estimates.

Decimal exp, ln and sqrt are correctly rounded. Adjacent representable
numbers enclose their exact values. Other operations round outwards.
"""
from decimal import Decimal, Context, ROUND_FLOOR, ROUND_CEILING
from fractions import Fraction as F

PREC = 80
DOWN = Context(prec=PREC, rounding=ROUND_FLOOR)
UP = Context(prec=PREC, rounding=ROUND_CEILING)
NEAR = Context(prec=PREC)


class I:
    def __init__(self, x=0, hi=None):
        if isinstance(x, I):
            self.lo, self.hi = x.lo, x.hi
        elif hi is not None:
            self.lo, self.hi = Decimal(x), Decimal(hi)
        else:
            f = F(x)
            self.lo = DOWN.divide(Decimal(f.numerator), Decimal(f.denominator))
            self.hi = UP.divide(Decimal(f.numerator), Decimal(f.denominator))
        assert self.lo <= self.hi

    def __add__(self, other):
        o = I(other)
        return I(DOWN.add(self.lo, o.lo), UP.add(self.hi, o.hi))

    __radd__ = __add__

    def __neg__(self):
        return I(self.hi.copy_negate(), self.lo.copy_negate())

    def __sub__(self, other):
        return self + -I(other)

    def __rsub__(self, other):
        return I(other) + -self

    def __mul__(self, other):
        o = I(other)
        pairs = [(a, b) for a in (self.lo, self.hi) for b in (o.lo, o.hi)]
        return I(min(DOWN.multiply(a, b) for a, b in pairs),
                 max(UP.multiply(a, b) for a, b in pairs))

    __rmul__ = __mul__

    def __truediv__(self, other):
        o = I(other)
        assert not o.lo <= 0 <= o.hi
        return self * I(DOWN.divide(1, o.hi), UP.divide(1, o.lo))

    def __rtruediv__(self, other):
        return I(other) / self

    def __pow__(self, n):
        assert isinstance(n, int)
        if n < 0:
            return 1 / (self ** (-n))
        result = I(1)
        for _ in range(n):
            result *= self
        return result

    def exp(self):
        return I(NEAR.next_minus(NEAR.exp(self.lo)), NEAR.next_plus(NEAR.exp(self.hi)))

    def ln(self):
        assert self.lo > 0
        return I(NEAR.next_minus(NEAR.ln(self.lo)), NEAR.next_plus(NEAR.ln(self.hi)))

    def sqrt(self):
        assert self.lo >= 0
        return I(max(Decimal(0), NEAR.next_minus(NEAR.sqrt(self.lo))),
                 NEAR.next_plus(NEAR.sqrt(self.hi)))

    def record(self):
        return dict(lo=str(self.lo), hi=str(self.hi))


def exp(x):
    return I(x).exp()


def cosh(x):
    return (exp(x) + exp(-I(x))) / 2
