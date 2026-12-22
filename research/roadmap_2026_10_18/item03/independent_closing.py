#!/usr/bin/env python3
"""Independent rational reconstruction of the actual-marginal closing.

No production/coordinator computational module is imported.  Saved local
upper intervals are premises.  All transcendental operations use rational
Taylor tails or integer square roots.  The source's old closing status is
retained and is not an acceptance input for the new comparison.
"""
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from math import isqrt, factorial
from pathlib import Path
from decimal import Decimal, localcontext
import argparse
import hashlib
import json

UNIT = 10**24


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def upper(x, grid=UNIT):
    y = Q(x) * grid
    return Q(-(-y.numerator // y.denominator), grid)


def lower(x, grid=UNIT):
    y = Q(x) * grid
    return Q(y.numerator // y.denominator, grid)


def root(x, grid=10**20):
    x = Q(x)
    require(x >= 0, 'Negative square root')
    y = x * grid**2
    k = isqrt(y.numerator // y.denominator)
    if Q(k*k, grid**2) < x:
        k += 1
    ans = Q(k, grid)
    require(ans*ans >= x, 'Incorrect square-root rounding')
    return ans


def exp_bounds(x):
    """Reduce to [0,1], use 48 terms, then square the enclosure."""
    x = Q(x)
    if x < 0:
        lo, hi = exp_bounds(-x)
        return lower(1/hi), upper(1/lo)
    halvings = 0
    while x > 1:
        x /= 2
        halvings += 1
    term = Q(1)
    partial = Q(1)
    for j in range(1, 49):
        term *= x / j
        partial += term
    tail = term * x / 49 / (1 - x/50)
    lo, hi = lower(partial), upper(partial + tail)
    for _ in range(halvings):
        lo, hi = lower(lo*lo), upper(hi*hi)
    return lo, hi


def exp_hi(x):
    return exp_bounds(x)[1]


def log_lower_integer(n):
    """2*atanh((u-1)/(u+1)), plus the dyadic exponent times ln 2."""
    require(n >= 1, 'Log domain')
    k = n.bit_length() - 1
    u = Q(n, 2**k)
    def partial(z):
        return 2 * sum((z**(2*j+1)/(2*j+1) for j in range(40)), Q(0))
    return lower(k*partial(Q(1, 3)) + partial((u-1)/(u+1)))


def hi(interval):
    return upper(Q(interval['hi']))


def dec(x):
    with localcontext() as ctx:
        ctx.prec = 40
        return str(Decimal(x.numerator)/Decimal(x.denominator))


def root_data(x, count, variant):
    q = Q(1, x)
    r = Q(1, isqrt(x))
    u, l, e = 11*r+6*q, 11*r+70*q, 11*r+102*q
    point = 4*q*(1+u)**2/((1-3*q)*(1-l)*(1-l-16*q))
    require(min(1-l-16*q, 1-e-16*q, 1-24*point) > 0, 'Root range domain')
    ratio = (1+u)**2/((1-e)*(1-e-16*q)*(1-24*point))
    chi = (ratio-1)**2/ratio
    if variant != 'range':
        theta = (1-q)*(1-3*q)*(1-7*q)
        numerators = {'averaged': 80*q,
                      'weighted': 10*q+24*q*r+4*q*q+14*q**3,
                      'modular': 5*q+34*q*r+11*q**3}
        dmax = 11*r+30*q
        d2 = root(numerators[variant]/theta)+30*q
        error = (2+dmax+16*q)*d2+16*q+24*point*(1+dmax)**2
        normalizer = (1-dmax)*(1-dmax-16*q)*(1-24*point)
        require(normalizer > 0, 'Root normalizer domain')
        chi = min(chi, error**2/normalizer**2)
    return upper(ratio**count), upper((1+chi)**count-1)


def restored(h, ratio, chi, price, tv_fraction):
    base = 1-(price-1)*h
    require(base > 0, 'Restoration numerator failed')
    return max(base/ratio, base-price*tv_fraction*root(chi))


def replay(path, variant='weighted', cap=None, tv_fraction=Q(1),
           symmetric_pairs=True, sharp_count=False, selection_exponent=None):
    data = json.loads(path.read_text())
    mid = data['middle']
    L, eta, a = Q(mid['length']), Q(data['middle_length_factor']), Q(data['a'])
    require(data['design']['slots'] == 72 and data['design']['queries'] == 6, 'Geometry')
    require(a == 72*Q(data['c']) and 2*a*L == eta, 'Block price formula')
    require(Q(data['c_density']) == a/(72-Q(data['design']['density_theta'])), 'Density conversion')
    require(Q(data['design']['density_theta']) == 1, 'Theta gate')
    split = data.get('orientation_split')
    if split:
        require(Q(split['polarized_fraction']) == Q(split['rejection_upper']) == 1,
                'Unreviewed split/rejection mode')
        require(split['split_at'] is None, 'Split-at not supported')
    price_exponent = eta if selection_exponent is None else Q(selection_exponent)
    if selection_exponent is not None:
        if 'exact_log_budget_middle' in data:
            from authenticate_exact_cap import verify
            verify(data,price_exponent)
        else:
            construction=data.get('fixed_cardinality_middle', {})
            require(0 < price_exponent <= eta
                    and Q(construction.get('actual_selected_exponent','0')) == price_exponent
                    and Q(construction['inherited_local_length']) == L,
                    'New selected cap requires the separately authenticated fixed-count construction')
    cap = cap if cap is not None else upper(exp_hi(price_exponent), 10**18) + Q(1, 10**18)
    require(exp_hi(price_exponent) < cap, 'Selected price cap too small')
    U, D, V = hi(mid['U0']), hi(mid['sharp']), hi(mid['variation'])
    err = upper(D*exp_hi(U+V))
    B = upper(exp_hi(U)+err)
    first = upper(D*exp_hi(hi(mid['positive'])+V))
    require(abs(first-hi(data['costs']['first_stage'])) < Q(1, 10**20), 'First-stage source mismatch')
    S = hi(data['upper']['S'])+hi(data['prefix']['exception_charge'])
    A = hi(data['upper']['A'])
    linear = Q(0)
    blocks, rows = [], []
    for row in mid['pieces']:
        x, loc = row['X'], row['local']
        q, r = Q(1, x), Q(1, isqrt(x))
        if sharp_count:
            count = (L/log_lower_integer(x)).numerator // (L/log_lower_integer(x)).denominator
        else:
            denominator = Q(69*(x.bit_length()-1), 100)
            bound = L/denominator
            count = -(-bound.numerator//bound.denominator)
        M, chi = root_data(x, count, variant)
        w = {key: Q(value) for key, value in loc['weights'].items()}
        require(min(w.values()) >= 0, 'Mixture positivity')
        h = upper((3*w['D']+2*w['S']+w['vL'])*r
                  +(6*w['R']+3*w['vD']+2*w['vS'])*r*r
                  +(2*w['C']+6*w['vR'])*r**3+2*w['vC']*r**4)
        Z = (1-q)*(1-2*q)
        rho = r*(1+q)/(1-q)
        gram = 1+rho+q*(1+rho)/(1-2*q)
        marginal = 2*q*(1-q)/((1-3*q)*(1-4*q))
        mass = 1-(2/Z+36)*q
        require(mass > 0 and marginal < 1, 'Old-F marginal conversion domain')
        kF = upper(((gram*r+(2/Z+36)*q)/mass+marginal**2)/(1-marginal))
        kE = Q(3, x-3)
        eps = upper((hi(loc['rows']['2']['f'])+hi(loc['rows']['2']['h']))*r)
        l0 = restored(h, M, chi, cap, tv_fraction)
        ellF = lower((l0-cap*kF)/(1-kF))
        ellE = lower((l0-cap*(eps+kE))/(1-kE))
        I2, I3, I4 = map(hi, row['degree_charges'])
        sf = upper(w['D']*hi(loc['F']['symmetric_coefficient'])*I2)
        se = upper(w['S']*hi(loc['E']['symmetric_coefficient'])*I2)
        af = upper(w['D']*hi(loc['F']['skew_coefficient'])*I2)
        ae = upper(w['S']*hi(loc['E']['skew_coefficient'])*I2)
        S += 2*(sf+se)+upper(hi(loc['S3'])*I3+hi(loc['S4'])*I4)
        A += 2*(af+ae)+upper(hi(loc['A3'])*I3)
        gains = max(Q(0), ellF/cap-err), max(Q(0), ellE/cap-err)
        require(0 <= min(gains) and max(gains) < B, 'Linear coefficient positivity')
        linear += lower(2*(gains[0]*sf+gains[1]*se))
        blocks.append(dict(h=h, M=M, chi=chi, kF=kF, kE=kE, eps=eps,
                           sf=sf, se=se, af=af, ae=ae))
        rows.append(dict(X=x, count=count, M=dec(M), chi=dec(chi), h=dec(h),
                         l0=dec(l0), ellF=dec(ellF), ellE=dec(ellE),
                         sf=dec(sf), se=dec(se), af=dec(af), ae=dec(ae)))
    require(abs(S-hi(data['S'])) < Q(1, 10**19), 'Reconstructed S mismatch')
    require(abs(A-hi(data['A'])) < Q(1, 10**19), 'Reconstructed A mismatch')
    sym, pairF, pairE = Q(0), Q(0), Q(0)
    pairs = []
    C = cap*cap
    for i, j in combinations_with_replacement(range(len(blocks)), 2):
        left, right = blocks[i], blocks[j]
        h = (1+left['h'])*(1+right['h'])-1
        M = left['M']*right['M']
        chi = (1+left['chi'])*(1+right['chi'])-1
        l0 = restored(h, M, chi, C, tv_fraction)
        kF, kE = max(left['kF'], right['kF']), max(left['kE'], right['kE'])
        eps = (1+left['eps'])*(1+right['eps'])-1
        ellF = lower((l0-C*kF)/(1-kF))
        ellE = lower((l0/2-C*(eps+kE))/(1-kE))
        gF, gE = max(Q(0), ellF/C-err), max(Q(0), ellE/C-err)
        require(max(gF, gE) < B, 'Quadratic coefficient positivity')
        multiplicity = 1 if i == j else 2
        f = lower(multiplicity*gF*left['af']*right['af'])
        e = lower(2*multiplicity*gE*left['ae']*right['ae'])
        s = lower(multiplicity*(gF*left['sf']*right['sf']+2*gE*left['se']*right['se']))
        pairF += f
        pairE += e
        if symmetric_pairs:
            sym += s
        pairs.append(dict(i=i, j=j, gF=dec(gF), gE=dec(gE),
                          F_discount=dec(f), E_discount=dec(e), S_discount=dec(s)))
    R = hi(mid['R'])
    epS = exp_hi(S)
    eAm, eAp = exp_bounds(A)
    cosh = upper((eAp+1/eAm)/2)
    reserved = upper(B*(epS*cosh-1)-linear-pairF-pairE-sym)
    matching = upper(B*exp_hi(S+A)*(R/2)**6)
    K = int(data['design']['K'])
    require(S < 1 and A < 1 and B < 3 and R < 2 and K >= 2**64, 'Wrap domain')
    # K^(-35/36) is decreasing. At K=2^64, K^(1/36)<4.
    wrap = 24*((1+Q(4, 2**64))**6-1)
    require(exp_hi(Q(2)) < 8 and wrap < Q(1, 10**16), 'Wrap cap proof')
    closing = upper(first+reserved+matching+wrap)
    result = dict(status='PASS_CONDITIONAL_ARITHMETIC' if closing < 1 else 'NO_CONTRACTION',
                  closing_upper=dec(closing), source_old_status=data['status'],
                  epsilon=data['c_density'], variant=variant, selected_price_cap=str(cap),
                  selected_price_exponent=str(price_exponent),
                  tv_fraction=str(tv_fraction), sharp_count=sharp_count,
                  symmetric_pairs=symmetric_pairs, S=dec(S), A=dec(A), B=dec(B), Rerr=dec(err),
                  costs={k: dec(v) for k, v in dict(first=first, reserved=reserved,
                         matching=matching, wrap=wrap).items()},
                  discounts={k: dec(v) for k, v in dict(linear=linear, F_skew_pair=pairF,
                         E_skew_pair=pairE, symmetric_pair=sym).items()},
                  rows=rows, unordered_pairs=pairs,
                  source=str(path), source_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),
                  scope='New comparison conditional on saved local bounds and named proof interfaces; no source theorem promotion')
    return result


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--source', type=Path, required=True)
    ap.add_argument('--output', type=Path, required=True)
    ap.add_argument('--variant', choices=('range', 'averaged', 'weighted', 'modular'), default='weighted')
    ap.add_argument('--cap', type=Q)
    ap.add_argument('--tv-fraction', type=Q, default=Q(1))
    ap.add_argument('--without-symmetric-pairs', action='store_true')
    ap.add_argument('--sharp-count', action='store_true')
    args = ap.parse_args()
    require(args.tv_fraction in (Q(1), Q(1, 2)), 'Unsupported restoration theorem')
    out = replay(args.source, args.variant, args.cap, args.tv_fraction,
                 not args.without_symmetric_pairs, args.sharp_count)
    out['script_sha256'] = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    args.output.write_text(json.dumps(out, indent=2)+'\n')
    print(json.dumps({k: v for k, v in out.items() if k not in ('rows', 'unordered_pairs')}, indent=2))


if __name__ == '__main__':
    main()
