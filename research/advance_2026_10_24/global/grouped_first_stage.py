#!/usr/bin/env python3
"""Tensor every selected folded-E difference at one common first cut."""
from fractions import Fraction as F
from math import factorial
from pathlib import Path
import sys
sys.dont_write_bytecode=True
ROOT=Path(__file__).resolve().parents[3]
sys.path.insert(0,str(ROOT/'research/push_2026_10_24/tools'))
from prime_envelope import I,exp

def check_source(source):
    assert source['orientation_split']['folded_one_stage'] is True
    for piece in source['middle']['pieces']:
        loc=piece['local'];w=loc['weights']
        total=F(w['vS'])+F(w['vD'])
        coefficient=F(loc['single_stage_folded_E']['coefficient']['hi'])
        assert F(loc['first_norm3']['hi'])>=2*total*coefficient
        assert F(loc['variation2']['hi'])>=4*total
        assert F(loc['collision4']['lo'])==F(loc['collision4']['hi'])==0
    return dict(status='PASS_TWO_EQUAL_ONE_STAGE_CUT_PRICES',
                pieces=len(source['middle']['pieces']),
                sharp_per_cut='D/2',variation_per_cut='V/2')

def error(sharp,variation,outside):
    sharp,variation,outside=map(I,(sharp,variation,outside))
    assert sharp.lo>=0 and variation.lo>=sharp.hi and outside.lo>=0
    d,v=sharp/2,variation/2
    n=4
    assert d.hi<n+2 and (d*v).hi<(n+2)**2
    partial=sum((2*d**k/F(factorial(k))*sum((v**l/F(factorial(l))for l in range(k)),I(0))
                 +(d*v)**k/F(factorial(k)**2)for k in range(1,n+1)),I(0))
    off_tail=2*exp(v)*d**(n+1)/(factorial(n+1)*(1-d/(n+2)))
    diag_tail=(d*v)**(n+1)/(factorial(n+1)**2*(1-d*v/(n+2)**2))
    grouped=exp(outside)*(partial+off_tail+diag_tail)
    old=sharp*exp(outside+variation)
    assert grouped.hi<=old.hi
    return grouped
