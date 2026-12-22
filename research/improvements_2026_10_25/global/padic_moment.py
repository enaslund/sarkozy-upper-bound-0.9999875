#!/usr/bin/env python3
"""Finite external p-adic moment with explicit small-prime discounts.

The output encloses a sufficient upper majorant, not the actual moment.
The old authenticated product bounds all unlisted primes. Finite depths
are retained and paid; no infinite group is used in the construction.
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
OLD_PATH = ROOT/'research/advance_2026_10_24/global/index_moments.py'
spec = importlib.util.spec_from_file_location('improvements_old_index', OLD_PATH)
OLD = importlib.util.module_from_spec(spec)
spec.loader.exec_module(OLD)
I = OLD.M.I


@lru_cache(None)
def primes(stop):
    assert stop >= 4
    flags = bytearray(b'\x01')*stop
    flags[:2] = b'\x00\x00'
    for p in range(2, isqrt(stop-1)+1):
        if flags[p]:
            flags[p*p:stop:p] = b'\x00'*len(range(p*p, stop, p))
    return tuple(p for p in range(3, stop, 4) if flags[p])


def odd_factor(p, a):
    x = I(p)
    z = (F(a, 18)*x.ln()).exp()
    return 1+x.sqrt()*(z-1)/(x-z)


@lru_cache(maxsize=32)
def correction(a, Q, stop=2**16, depth=64):
    a = F(a)
    assert 0 < a <= F(3, 2500) and 7 < Q <= 2**40
    assert 7 <= stop <= Q and depth >= 3
    zmax = (a/18*I(Q).ln()).exp()
    assert zmax.hi <= F(5, 4)
    # For p>=3 and z<=5/4, sqrt(p)/(p-z)<=sqrt(p+1)/(p-1).
    # After squaring, the endpoint difference is
    # (8p^2-31p+25)/16 >= 1/4, increasing for p>=3.
    assert 8*3**2-31*3+25 == 4
    selected = [p for p in primes(stop) if p >= 7]
    saving = I(0)
    records = []
    for p in selected:
        x = I(p)
        z = (a/18*x.ln()).exp()
        old = 1+(x+1).sqrt()/(x-1)*(z-1)
        new = odd_factor(p, a)
        coupon = old.ln()-new.ln()
        assert coupon.lo >= 0
        saving += coupon
        if len(records) < 8:
            records.append(dict(p=p, old=old.record(), new=new.record(),
                                log_saving=coupon.record()))
    z2 = (a/18*I(2).ln()).exp()
    two = 1+(z2-1)*(1/I(2).sqrt()+z2/(2-z2))
    three = odd_factor(3, a)
    eps3 = I(F(1, 3**depth))
    # Q bounds the number of odd external primes, including 3.
    odd_error = Q*eps3*zmax**depth/(1-eps3)
    eps2 = I(F(1, 2**depth))
    two_error = eps2*z2**(depth+1)/(1-eps2)
    replacement = two.ln()+three.ln()-a/36*I(144).ln()
    difference = replacement-saving+odd_error+two_error
    return dict(log_correction=difference, small_prime_log_saving=saving,
                base_replacement=replacement, odd_finite_error=odd_error,
                two_finite_error=two_error, two_factor=two,
                three_factor=three, sample_factors=records,
                counted_odd_primes=len(selected),
                prime_list_sha256=sha256(','.join(map(str, selected)).encode()).hexdigest())


def evaluate(a, Q, K, stop=2**16, depth=64):
    a = F(a)
    old = OLD.moment(a, Q, K)
    data = correction(a, Q, stop, depth)
    # Fix the authenticated old upper endpoint as a scalar majorant.
    log_majorant = I(old.hi).ln()+data['log_correction']
    value = log_majorant.exp()
    assert value.hi < old.hi
    fraction = F(value.hi)
    cap = F(-((-fraction.numerator*10**30)//fraction.denominator), 10**30)
    paths = [Path(__file__), OLD_PATH, Path(OLD.M.__file__), OLD.table_path(Q),
             ROOT/'research/handoff_2026_10_23/tools/conditional_scalars.py',
             ROOT/'research/roadmap_2026_10_18/item13/PADIC_EXTERNAL_COUPLING.md',
             ROOT/'research/roadmap_2026_10_18/item13/TWO_ADIC_EXTERNAL_COUPLING.md']
    return dict(status='PASS_FINITE_PADIC_MOMENT_UPPER_MAJORANT',
                a=str(a), c=str(a/72), Q=Q, K=K, small_prime_stop=stop,
                depth=depth, odd_modulus_exponent=2*depth,
                two_modulus_exponent=2*depth+1,
                old_field_moment=old.record(), moment=value.record(),
                operative_upper=str(cap),
                log_majorant=log_majorant.record(),
                correction={k:(v.record() if isinstance(v, I) else v)
                            for k, v in data.items()},
                semantics='Only the upper endpoint bounds the finite physical moment.',
                source_sha256={str(p.relative_to(ROOT)):sha256(p.read_bytes()).hexdigest()
                               for p in paths})


def moment(a, Q, K=1000000, stop=2**16, depth=64):
    result = evaluate(a, Q, K, stop, depth)
    return I(F(result['operative_upper']))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--a', default='887239883/1000000000000')
    parser.add_argument('--Q', type=int, default=19951586)
    parser.add_argument('--K', type=int, default=893212)
    parser.add_argument('--small-prime-stop', type=int, default=2**16)
    parser.add_argument('--depth', type=int, default=64)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    result = evaluate(F(args.a), args.Q, args.K, args.small_prime_stop, args.depth)
    args.output.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({k:result[k] for k in ('status', 'a', 'moment', 'old_field_moment')}))
