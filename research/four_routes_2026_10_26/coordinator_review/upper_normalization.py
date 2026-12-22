#!/usr/bin/env python3
"""Retain the common positive upper-reference normalizer in assigned prices."""
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
from hashlib import sha256

DEG=dict(zip('LDSRC',(0,1,1,2,3)))
MULT=dict(zip('LDSRC',(1,3,2,6,2)))


def factors(source):
    out=[];scale=10**100;grid=10**30
    for row in source['rows']:
        y=int(row['Y']);r=F(isqrt(scale*scale//y),scale)
        assert y*r*r<=1
        z=F(0)
        for state,w in row['weights'].items():
            d=sum(DEG[t] for t in state);m=MULT[state[0]]*MULT[state[1]]
            z+=m*(F(w)*r**d+F(row['reserved_weights'][state])*r**(d+1))
        assert z>=1
        exact=1/z;c=F(-((-exact.numerator*grid)//exact.denominator),grid)
        assert 0<exact<=c<=1
        out.append(dict(X=int(row['X']),Y=y,radial_lower=str(r),normalizer_lower=str(z),factor=str(c)))
    return out


def install(case,I):
    rows=factors(case.upper);old=case.upper_price
    def new(a):
        s,t=old(a);ds=I(0);da=I(0)
        for row,normal in zip(case.upper['rows'],rows):
            c=F(normal['factor']);charges={}
            for term in row['terms']:
                length=term['product_log_upper'];length=F(length['hi']) if isinstance(length,dict) else F(length)
                charges[int(term['degree'])]=I(term['charge']['hi'])*(2*(F(a)-case.upper_a0)*I(length)).exp()
            values={k:sum((F(v)*charges[int(d)] for d,v in p.items()),I(0)) for k,p in row['comparison'].items()}
            ds+=(1-c)*(values['repair']+values['deletion']);da+=(1-c)*values['skew']
        return s-ds,t-da
    case.upper_price=new
    return dict(pieces=rows,source_sha256={str(Path(__file__)):sha256(Path(__file__).read_bytes()).hexdigest()},
                scope='Same physical upper laws and fixed partitions; every upper norm envelope retains1/P_mu. Tail and chosen middle K/Q diagonals unchanged.')
