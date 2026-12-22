#!/usr/bin/env python3
"""Cheap positive background and mean tails, with uniform restoration.

No multiset of background pieces is enumerated. Each step removes an
upper bound on one already used block's chosen reciprocal weight.
"""
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import factorial
from restoration import I,Restoration,maximum


def falling_mass(rows,coefficients,degree,selected=()):
    """Lower unordered distinct weight, uniformly in the selected blocks."""
    mass=sum((c*r['starts']for c,r in zip(coefficients,rows)),F(0))
    largest=max((c/F(r['X'])for c,r in zip(coefficients,rows)),default=F(0))
    excluded=sum((coefficients[i]/rows[i]['X']for i in selected),F(0))
    lower=F(1,factorial(degree))
    for j in range(degree):lower*=max(F(0),mass-excluded-j*largest)
    return lower


def coupon(system,sides,q,*,background_degrees=(3,4),mean_degrees=(5,6),pool=None):
    """Return additional gains and two mean coupons, disjoint from degrees<=4.

    The caller adds background_extra[T][m] to its degree1/2 variance gain
    and must check the resulting gain below one. Extra backgrounds are
    included only when the selected-only margin minus R is nonnegative,
    so the original positive-part operation cannot lose this increment.
    """
    assert len(sides)==len(q)==len(system.rows)
    assert all(F(value)>=0 for value in q)
    assert all(side['left']>=0 and side['right']>=0 for side in sides)
    assert all(row['starts']>=0 for row in system.rows)
    assert tuple(sorted(set(background_degrees)))==tuple(background_degrees)
    assert tuple(sorted(set(mean_degrees)))==tuple(mean_degrees)
    assert all(3<=k<=4 for k in background_degrees)
    assert all(5<=k<=6 for k in mean_degrees)
    rows=system.rows;N=len(rows)
    pool=tuple(range(N))if pool is None else tuple(pool)
    assert pool and len(set(pool))==len(pool)and min(pool)>=0 and max(pool)<N
    poolset=set(pool)
    mask=lambda values:[value if i in poolset else F(0)for i,value in enumerate(values)]
    worst=dict(rows[0],vD=F(0),H=F(1),starts=F(0))
    for field in('h','M','chi','eps','kf','ke'):
        worst[field]=max(rows[i][field]for i in pool)
    enlarged=Restoration([*rows,worst],system.C,system.R)
    extra={'F':{},'E':{}}
    degrees={k:{'F':{},'E':{}}for k in background_degrees}
    minimum_base={family:None for family in extra}
    for size in(1,2):
        for m in combinations_with_replacement(range(N),size):
            d=system.data(m)
            for family,coeffs in(('F',mask(system.cf)),('E',mask(system.ce))):
                k=d['kf'if family=='F'else'ke']
                base=(d['ell']/d['C']-k-(d['eta']if family=='E'else 0))/(1-k)-system.R
                previous=minimum_base[family]
                minimum_base[family]=base.lo if previous is None else min(previous,base.lo)
                value=I(0)
                for degree in background_degrees:
                    term=I(0)
                    if base.lo>=0:
                        joint=enlarged.data(m+(N,)*degree)
                        correction=k+(joint['eta']if family=='E'else 0)
                        restored=maximum(0,joint['ell']/d['C']-
                                           system.C**degree*correction)/(1-k)
                        term=falling_mass(rows,coeffs,degree,m)*restored
                    degrees[degree][family][m]=term
                    value+=term
                extra[family][m]=value
    cf=mask(system.cf)
    cl=mask([c+side['left']/row['H']for c,side,row in zip(system.cf,sides,rows)])
    cr=mask([c+side['right']/row['H']for c,side,row in zip(system.cf,sides,rows)])
    eq=mask([d+qi for d,qi in zip(system.ce,q)])
    ratio=max((d/e for d,e in zip(mask(system.ce),eq)if e),default=F(0))
    assert 0<=ratio<=1
    meanF={};meanQ={}
    for degree in mean_degrees:
        joint=enlarged.data((N,)*degree)
        fm=(2*falling_mass(rows,cf,degree)+falling_mass(rows,cl,degree)+
            falling_mass(rows,cr,degree))
        meanF[degree]=fm*joint['ell']
        qm=(1-ratio**degree)*falling_mass(rows,eq,degree)
        meanQ[degree]=2*qm*maximum(0,joint['ell']-joint['C']*joint['eta'])
    return dict(status='PASS_COARSE_FINITE_TAIL_GATES',pool_indices=pool,background_extra=extra,
                background_by_degree=degrees,mean_F_by_degree=meanF,
                mean_Q_by_degree=meanQ,mean_F=sum(meanF.values(),I(0)),
                mean_Q=sum(meanQ.values(),I(0)),minimum_selected_margin=minimum_base,
                maximum_empty_Q_ratio=ratio,
                worst_restoration={k:worst[k]for k in('h','M','chi','eps')})
