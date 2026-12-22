#!/usr/bin/env python3
"""Outward prime moments for a continuously variable exponent and cutoff.

This is a finite arithmetic certificate. It does not change the local law.
See PRIME_MOMENTS.md for the Taylor and alternating-log bounds.
"""
from decimal import Context, Decimal, ROUND_FLOOR, ROUND_CEILING, ROUND_HALF_EVEN
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from math import factorial
from pathlib import Path
import argparse
import json
import sys
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT/'research/push_2026_10_24/tools'))
from prime_envelope import I, exp
from prime_product import selected_primes

PRECISION = 48
DOWN = Context(prec=PRECISION, rounding=ROUND_FLOOR)
UP = Context(prec=PRECISION, rounding=ROUND_CEILING)
NEAR = Context(prec=PRECISION, rounding=ROUND_HALF_EVEN)
ORDER = 6
KEYS = [(j, k) for j in range(1, 5) for k in range(j, ORDER+2)]
CUTOFFS = [19951586]


def source_hashes():
    paths = [Path(__file__).resolve(),
             ROOT/'research/handoff_2026_10_23/tools/prime_product.py']
    return {str(p.relative_to(ROOT)): sha256(p.read_bytes()).hexdigest() for p in paths}


def compute(cutoffs, output=None):
    cutoffs = sorted(set(cutoffs))
    assert cutoffs and min(cutoffs) > 7
    started = time.monotonic()
    primes = selected_primes(cutoffs[-1])
    sums = {key: [Decimal(0), Decimal(0)] for key in KEYS}
    digest = sha256()
    count = total = 0
    last = None
    rows = []
    next_cut = 0

    def save(cutoff):
        nonlocal next_cut
        rows.append(dict(Q=cutoff, prime_count=count, prime_sum=total, last=last,
            prime_sha256=digest.hexdigest(),
            moments={f'{j},{k}': dict(lo=str(v[0]), hi=str(v[1]))
                     for (j,k),v in sums.items()}))
        next_cut += 1
        if output:
            record = dict(status='PASS' if next_cut == len(cutoffs) else 'PARTIAL',
                precision=PRECISION, order=ORDER, rows=rows,
                source_sha256=source_hashes(), seconds=time.monotonic()-started)
            output.write_text(json.dumps(record, indent=2)+'\n')
        print('CUTOFF', cutoff, count, round(time.monotonic()-started, 1), flush=True)

    for p in primes:
        while next_cut < len(cutoffs) and p >= cutoffs[next_cut]:
            save(cutoffs[next_cut])
        logarithm = NEAR.ln(Decimal(p))
        square_root = NEAR.sqrt(Decimal(p+1))
        b = [DOWN.divide(NEAR.next_minus(logarithm), 18),
             UP.divide(NEAR.next_plus(logarithm), 18)]
        delta = [DOWN.divide(NEAR.next_minus(square_root), p-1),
                 UP.divide(NEAR.next_plus(square_root), p-1)]
        bp = [[Decimal(1), Decimal(1)], b]
        dp = [[Decimal(1), Decimal(1)], delta]
        for k in range(2, ORDER+2):
            bp.append([DOWN.multiply(bp[-1][0], b[0]), UP.multiply(bp[-1][1], b[1])])
        for j in range(2, 5):
            dp.append([DOWN.multiply(dp[-1][0], delta[0]), UP.multiply(dp[-1][1], delta[1])])
        for j,k in KEYS:
            low, high = sums[j,k]
            sums[j,k] = [DOWN.add(low, DOWN.multiply(dp[j][0], bp[k][0])),
                         UP.add(high, UP.multiply(dp[j][1], bp[k][1]))]
        digest.update(p.to_bytes(4, 'big'))
        count += 1
        total += p
        last = p
        if count % 200000 == 0:
            print('PRIMES', count, p, round(time.monotonic()-started, 1), flush=True)
    while next_cut < len(cutoffs):
        save(cutoffs[next_cut])
    return dict(status='PASS', precision=PRECISION, order=ORDER, rows=rows,
                source_sha256=source_hashes(), seconds=time.monotonic()-started)


@lru_cache(None)
def stirling(k, j):
    if k == j == 0:
        return 1
    if min(k, j) <= 0 or j > k:
        return 0
    return j*stirling(k-1, j)+stirling(k-1, j-1)


def log_product(a, row):
    a = F(a)
    assert 0 <= a <= F('.002')
    moments = {tuple(map(int,k.split(','))): I(v['lo'], v['hi'])
               for k,v in row['moments'].items()}
    bmax = I(row['Q']).ln()/18
    powers = {}
    for j in range(1, 5):
        partial = sum((F(factorial(j)*stirling(k,j), factorial(k))*a**k*moments[j,k]
                       for k in range(j, ORDER+1)), I(0))
        tail = exp(j*a*bmax)*F(j**(ORDER+1), factorial(ORDER+1))*a**(ORDER+1)*moments[j,ORDER+1]
        powers[j] = I(partial.lo, (partial+tail).hi)
    lower = powers[1]-powers[2]/2+powers[3]/3-powers[4]/4
    upper = powers[1]-powers[2]/2+powers[3]/3
    return I(lower.lo, upper.hi)


def moment(a, Q, K=1000000, record=None):
    assert isinstance(K, int) and K >= 2
    record = record or json.loads((HERE/'prime_moments.json').read_text())
    assert record['status'] == 'PASS'
    assert record['source_sha256'] == source_hashes()
    row = next(r for r in record['rows'] if r['Q'] == Q)
    return exp(log_product(a, row)+F(a)/36*I(144*K).ln())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cutoffs', type=int, nargs='+', default=CUTOFFS)
    parser.add_argument('--output', type=Path, default=HERE/'prime_moments.json')
    args = parser.parse_args()
    record = compute(args.cutoffs, args.output)
    args.output.write_text(json.dumps(record, indent=2)+'\n')


if __name__ == '__main__':
    main()
