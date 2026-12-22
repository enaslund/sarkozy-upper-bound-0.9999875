#!/usr/bin/env python3
"""Quartic restoration alternatives, computed in one tuple pass.

A selected leading-envelope class retains its exact envelope coefficient.
A class using the full centered norm instead retains the full norm price.
The two alternatives are never added to one another.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import factorial,prod
from pathlib import Path
import sys
sys.dont_write_bytecode=True
ROOT=Path(__file__).resolve().parents[3]
sys.path.insert(0,str(ROOT/'research/continuation_2026_10_24/envelopes'))
from restoration import I


def components(system,sf,se,gf,ge,bf,be,kff4,kee4):
    assert all(len(v)==len(system.rows)for v in(sf,se,gf,ge,bf,be))
    assert all(F(v)>=0 for values in(sf,se,gf,ge,bf,be)for v in values)
    mixed={3:I(0),4:I(0)}
    pure={family:{kind:I(0)for kind in('envelope','full')}for family in('F','E')}
    maximum=I(0)
    for selected in system.multisets((3,4)):
        k=len(selected)
        denominator=2**(k-1)*prod(factorial(c)for c in Counter(selected).values())
        for family,s,g,b,cap in(('F',sf,gf,bf,F(kff4)),('E',se,ge,be,F(kee4))):
            gain=system.gain(selected,family,aligned=(family=='E'))
            assert 0<=gain.lo<=gain.hi<1
            maximum=I(max(maximum.lo,gain.lo),max(maximum.hi,gain.hi))
            value=I(0)
            for mask in product((False,True),repeat=k):
                if sum(mask)%2 or all(mask):continue
                value+=prod(g[i]if is_skew else s[i]for i,is_skew in zip(selected,mask))
            mixed[k]+=gain*value/denominator
            if k==4:
                pure[family]['envelope']+=gain*cap*prod(b[i]for i in selected)/denominator
                pure[family]['full']+=gain*prod(g[i]for i in selected)/denominator
    return dict(mixed_by_degree=mixed,pure=pure,maximum_gain=maximum)


def select(record,t=1,*,envelope_F=True,envelope_E=True):
    t=I(t)
    by_degree={k:t**k*v for k,v in record['mixed_by_degree'].items()}
    choices={'F':'envelope'if envelope_F else'full',
             'E':'envelope'if envelope_E else'full'}
    for family,kind in choices.items():by_degree[4]+=t**4*record['pure'][family][kind]
    return dict(total=sum(by_degree.values(),I(0)),by_degree=by_degree,
                pure_choices=choices,maximum_gain=record['maximum_gain'])
