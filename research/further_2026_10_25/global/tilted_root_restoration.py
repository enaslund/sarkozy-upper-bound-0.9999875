#!/usr/bin/env python3
"""Finite restoration interface; local input bounds remain explicit premises."""
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import argparse
import hashlib
import json
import sys

sys.dont_write_bytecode = True
GRID = 10**40


def upper(x):
    x = F(x)
    return F(-((-x.numerator*GRID)//x.denominator), GRID)


def root_upper(x):
    x = F(x)
    assert x >= 0
    n = isqrt((x.numerator*GRID*GRID)//x.denominator)
    return F(n if n*n*x.denominator == x.numerator*GRID*GRID else n+1, GRID)


def bound(*, old_ratio, old_variance, parameter, square_error,
          centered_linear_row, mean_linear, conditional_linear,
          score_bound, count=1):
    R, chi, t, e, ell, h, c, b = map(F, (
        old_ratio, old_variance, parameter, square_error,
        centered_linear_row, mean_linear, conditional_linear, score_bound))
    assert R >= 1 and min(chi, t, e, ell, h, c, b) >= 0
    assert isinstance(count, int) and count >= 0
    assert t*c < 1
    z = 1+t*t-2*t*h-t*t*e
    assert z > 0
    d = upper(((1+t*t)*root_upper(chi)+2*t*ell+t*t*e)/z)
    ratio = upper(R*(1+t*b)**2/(1-t*c)**2)
    variance = upper(d*d)
    return dict(normalizer_lower=str(z), marginal_l2_upper=str(d),
                single_ratio=str(ratio), single_variance=str(variance),
                M=str(upper(ratio**count)),
                chi=str(upper((1+variance)**count-1)), count=count,
                selected=False)


def finite_replay():
    # Uniform three-point reference. K has mass one and unequal marginals.
    K = [[F(x, 10) for x in row] for row in
         ((18, 3, 6), (3, 9, 12), (6, 12, 21))]
    H = [
        [[F(x, 5) for x in row] for row in table]
        for table in (((1, -2, 1), (-2, 2, 0), (1, 0, -1)),
                      ((0, 1, 2), (1, -1, 1), (2, 1, 0)),
                      ((-1, 0, 1), (0, 1, -2), (1, -2, 2)))]
    n = len(K)
    average = lambda values: sum(values, F(0))/n
    rows = lambda A: [average(row) for row in A]
    center = lambda v: [x-average(v) for x in v]
    square_norm = lambda v: average([x*x for x in v])
    mass = average(rows(K))
    K = [[x/mass for x in row] for row in K]
    m = rows(K)
    L = [[K[i][j]*average([v[i][j] for v in H])
          for j in range(n)] for i in range(n)]
    B = [[K[i][j]*average([v[i][j]**2 for v in H])
          for j in range(n)] for i in range(n)]
    E = [[B[i][j]-K[i][j] for j in range(n)] for i in range(n)]
    # Hilbert--Schmidt dominates the operator norm, with probability weights.
    e = root_upper(average([average([x*x for x in row]) for row in E]))
    l = rows(L)
    t = F(1, 10)
    data = bound(old_ratio=max(m)/min(m),
                 old_variance=square_norm([v-1 for v in m]),
                 parameter=t, square_error=e,
                 centered_linear_row=root_upper(square_norm(center(l))),
                 mean_linear=abs(average(l)),
                 conditional_linear=max(abs(x/y) for x, y in zip(l, m)),
                 score_bound=max(abs(x) for v in H for row in v for x in row),
                 count=3)
    U = [[K[i][j]+2*t*L[i][j]+t*t*B[i][j]
          for j in range(n)] for i in range(n)]
    z = average(rows(U))
    new = [v/z for v in rows(U)]
    variance = square_norm([v-1 for v in new])
    assert min(new) > 0 and average(new) == 1 and new != m
    assert z >= F(data['normalizer_lower'])
    assert variance <= F(data['single_variance'])
    assert max(new)/min(new) <= F(data['single_ratio'])
    assert (1+variance)**3-1 <= F(data['chi'])
    return dict(status='PASS_FINITE_TILTED_ROOT_RESTORATION_INTERFACE',
                actual_marginal=list(map(str, new)),
                actual_variance=str(variance), bounds=data,
                scope='Algebraic transfer and finite replay; local premises are not certified.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    result = finite_replay()
    root = Path(__file__).resolve().parents[3]
    result['source_sha256'] = {str(p.relative_to(root)): hashlib.sha256(p.read_bytes()).hexdigest()
        for p in (Path(__file__), Path(__file__).with_name('TILTED_ROOT_RESTORATION.md'))}
    args.output.write_text(json.dumps(result, indent=2)+'\n')
    print(result['status'])
