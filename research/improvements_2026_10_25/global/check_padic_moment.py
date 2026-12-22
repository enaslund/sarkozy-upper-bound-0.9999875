#!/usr/bin/env python3
"""Independent rational replay of finite p-adic small-prime discounts.

Does not import the author or its interval class, sieve, or factor code.
The already authenticated field-moment theorem is a shared premise.
"""
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from math import isqrt
from pathlib import Path
import argparse
import importlib.util
import json
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
COORD = ROOT/'research/roadmap_2026_10_18/coordinator'
sys.path.insert(0, str(COORD))
from check_exact_block_price_review import I
from check_class3_prime_moment_review import sqrt

OLD_PATH = ROOT/'research/advance_2026_10_24/global/index_moments.py'
spec = importlib.util.spec_from_file_location('improvements_checked_index', OLD_PATH)
OLD = importlib.util.module_from_spec(spec)
spec.loader.exec_module(OLD)


@lru_cache(None)
def prime_list(stop):
    # Independently use only odd sieve positions.
    flags = bytearray(b'\x01')*((stop+1)//2)
    flags[0] = 0
    for p in range(3, isqrt(stop-1)+1, 2):
        if flags[p//2]:
            first = p*p//2
            flags[first::p] = b'\x00'*len(flags[first::p])
    return tuple(p for p in range(7, stop, 4) if flags[p//2])


@lru_cache(maxsize=16)
def adjustment(a, Q, stop, m):
    assert 0 < a <= F(3, 2500) and 7 <= stop <= Q <= 2**40 and m >= 3
    theta = a/18
    def local(p):
        z = (theta*I(p).log()).exp()
        return 1+sqrt(I(p))*(z-1)/(p-z)
    saving = I(0)
    for p in prime_list(stop):
        z = (theta*I(p).log()).exp()
        field = 1+sqrt(I(p+1))*(z-1)/(p-1)
        saving += field.log()-local(p).log()
    z = (theta*I(2).log()).exp()
    two = 1+(z-1)*(1/sqrt(I(2))+z/(2-z))
    max_z = (theta*I(Q).log()).exp()
    assert max_z.hi <= F(5, 4)
    eps = F(1, 3**m)
    eodd = Q*eps*(m*theta*I(Q).log()).exp()/(1-eps)
    eps = F(1, 2**m)
    etwo = eps*((m+1)*theta*I(2).log()).exp()/(1-eps)
    value = two.log()+local(3).log()-a/36*I(144).log()-saving+eodd+etwo
    return value


def cap(a, Q, K, stop=2**16, m=64):
    a = F(a)
    prior = OLD.moment(a, Q, K)
    value = (I(F(prior.hi)).log()+adjustment(a, Q, stop, m)).exp()
    upper = F(-((-value.hi.numerator*10**30)//value.hi.denominator), 10**30)
    return upper, value


def check(path):
    record = json.loads(path.read_text())
    assert record['status'] == 'PASS_FINITE_PADIC_MOMENT_UPPER_MAJORANT'
    for name, expected in record['source_sha256'].items():
        assert sha256((ROOT/name).read_bytes()).hexdigest() == expected, name
    a = F(record['a'])
    Q, K, stop, m = (record[k] for k in ('Q', 'K', 'small_prime_stop', 'depth'))
    upper, value = cap(a, Q, K, stop, m)
    assert value.hi <= F(record['operative_upper'])
    assert upper == F(record['operative_upper'])
    exact_primes = prime_list(stop)
    assert len(exact_primes) == record['correction']['counted_odd_primes']
    assert sha256(','.join(map(str, exact_primes)).encode()).hexdigest() == record['correction']['prime_list_sha256']
    assert upper < F(record['old_field_moment']['hi'])
    return dict(status='PASS_INDEPENDENT_RATIONAL_PADIC_MOMENT',
                a=str(a), Q=Q, K=K, depth=m, small_prime_count=len(exact_primes),
                operative_upper=str(upper),
                independent_interval=dict(lo=str(value.lo), hi=str(value.hi)),
                producer_sha256=sha256(path.read_bytes()).hexdigest(),
                source_sha256={str(p.relative_to(ROOT)):sha256(p.read_bytes()).hexdigest()
                               for p in (Path(__file__), OLD_PATH,
                                   COORD/'check_exact_block_price_review.py',
                                   COORD/'check_class3_prime_moment_review.py',
                                   COORD/'check_fixed_middle_complete_review.py',
                                   COORD/'check_fixed_upper_charge_review.py',
                                   COORD/'check_upper_block_charge_review.py')})


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--moment', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    result = check(args.moment)
    args.output.write_text(json.dumps(result, indent=2)+'\n')
    print(result['status'], result['operative_upper'])
