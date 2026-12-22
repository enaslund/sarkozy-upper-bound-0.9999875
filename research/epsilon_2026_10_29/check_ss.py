#!/usr/bin/env python3
"""Fresh elementary scalar replay of the six-query SS cap1.208.

No historical graph histogram or selected matrix witness is loaded.
The graph has6 edges; its51 nonstars all use the two-witness primitive
of P16.4. P14.4 gives the deliberately coarse12-feature Gram bound
1+88r on the injective-nine half. See H-U.5 in the standalone handoff.
"""
from fractions import Fraction as F
from review_interval import I, fmt

def prove():
    q=I(F(1,2**47));r=q.sqrt()
    gamma=1+88*r
    density=1/(1-8*q)**2
    remainder=(102*density+192)*q
    epsilon=6*q+remainder
    z=1-epsilon
    assert z.lo>F(1,2)
    ratio=1+13*q
    # Exact row-count ratio, independent of the rough remainder.
    ratio_excess=4*q*(3-17*q)/((1-7*q)*(1-11*q))
    assert ratio_excess.hi<(13*q).lo
    old=81*q/(1-89*q)
    leading=1+I(2).sqrt()
    c=(gamma*leading*r+remainder)/z
    marginal=13*q
    rho=ratio*(c+marginal**2)
    kinf=8*ratio/z.sqrt()
    correction_sup=13*q+kinf*(13*q)/(1-rho)
    assert rho.hi<1 and (2*correction_sup).hi<1
    correction=2*correction_sup*(c+marginal)
    skew=((gamma*leading*r/2+remainder)/z+correction)/r
    symmetric=skew+old/r
    new_full=c+correction
    block=(old**2+new_full**2)/r
    cap=F('1.208')
    assert symmetric.hi<cap and skew.hi<cap
    assert old.hi<F(1,2) and new_full.hi<F(1,2) and block.hi<cap
    return locals()

if __name__=='__main__':
    a=prove()
    for k in ('symmetric','skew','rho','correction_sup','block'):
        print(k,fmt(a[k].hi))
    print('PASS_FRESH_ELEMENTARY_SS_SCALAR_CAP')
