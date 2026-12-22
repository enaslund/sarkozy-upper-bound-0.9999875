#!/usr/bin/env python3
"""Restoration and mean coefficients for N_beta=lambda+beta Ffold+H.

These are algebraic consumers of newly authenticated reference rows.
They do not reprice an old source or assert the new Gram protection gate.
At beta=2 they reproduce the frozen coupon formulas exactly.
"""
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import prod
from pathlib import Path
import sys
sys.dont_write_bytecode=True
ROOT=Path(__file__).resolve().parents[3]
sys.path.insert(0,str(ROOT/'research/continuation_2026_10_24/envelopes'))
from restoration import I,Restoration,maximum
from coarse_tail_coupons import falling_mass
from matching_mean import coupon as mean_q_coupon


class RestorationBeta(Restoration):
    def __init__(self,rows,C,R,beta=2):
        self.beta=F(beta)
        assert 1<=self.beta<=2
        super().__init__(rows,C,R)
        # Eadd+G still polarizes to the full Ffold with coefficient vD.
        self.c_polarization=self.cf[:]
        # Only the EXPLICIT additional Ffold in N0_beta-mu can be used
        # as an outside common-F background or alongside a chosen K tag.
        self.cf=[(self.beta-1)*c for c in self.c_polarization]


def mean_f_coupon(system,sides,max_degree=4):
    """Empty-Q mean, with the three correctly separated positive branches."""
    assert isinstance(system,RestorationBeta)
    assert len(sides)==len(system.rows)
    assert all(F(s['left'])>=0 and F(s['right'])>=0 for s in sides)
    cp=system.c_polarization;cf=system.cf
    left=[c+F(side['left'])/row['H']for c,side,row in zip(cf,sides,system.rows)]
    right=[c+F(side['right'])/row['H']for c,side,row in zip(cf,sides,system.rows)]
    totals={};positive={}
    for degree in range(1,max_degree+1):
        total=I(0);count=0
        for selected in system.multisets((degree,)):
            coefficient=(2*prod(cp[i]for i in selected)+
                         prod(left[i]for i in selected)+prod(right[i]for i in selected))
            weight=system.choice_weight((),selected,[F(1)]*len(cp))
            ell=system.data(selected)['ell']
            total+=coefficient*weight*ell
            count+=ell.lo>0
        totals[degree]=total;positive[degree]=count
    return sum(totals.values(),I(0)),totals,positive


def tail_coupon(system,sides,q,*,background_degrees=(3,4),mean_degrees=(5,6),pool=None):
    """The same finite-tail proof, with beta-dependent physical coefficients.

    The caller retains the old degree-disjointness and final-gain<1 gates.
    Selected variance configurations have size only one or two.
    """
    assert isinstance(system,RestorationBeta)
    assert len(sides)==len(q)==len(system.rows)
    q=list(map(F,q))
    assert min(q,default=F(0))>=0
    assert all(F(s['left'])>=0 and F(s['right'])>=0 for s in sides)
    assert all(r['starts']>=0 for r in system.rows)
    assert tuple(sorted(set(background_degrees)))==tuple(background_degrees)
    assert tuple(sorted(set(mean_degrees)))==tuple(mean_degrees)
    assert all(3<=k<=4 for k in background_degrees)
    assert all(5<=k<=6 for k in mean_degrees)
    rows=system.rows;N=len(rows);pool=tuple(range(N))if pool is None else tuple(pool)
    assert pool and len(set(pool))==len(pool)and min(pool)>=0 and max(pool)<N
    poolset=set(pool)
    mask=lambda values:[value if i in poolset else F(0)for i,value in enumerate(values)]
    worst=dict(rows[0],vD=F(0),H=F(1),starts=F(0))
    for field in('h','M','chi','eps','kf','ke'):worst[field]=max(rows[i][field]for i in pool)
    enlarged=Restoration([*rows,worst],system.C,system.R)
    extra={'F':{},'E':{}};degrees={k:{'F':{},'E':{}}for k in background_degrees}
    minimum_base={family:None for family in extra}
    for size in(1,2):
        for selected in combinations_with_replacement(range(N),size):
            d=system.data(selected)
            for family,coefficients in(('F',mask(system.cf)),('E',mask(system.ce))):
                k=d['kf'if family=='F'else'ke']
                base=(d['ell']/d['C']-k-(d['eta']if family=='E'else 0))/(1-k)-system.R
                previous=minimum_base[family]
                minimum_base[family]=base.lo if previous is None else min(previous,base.lo)
                total=I(0)
                for degree in background_degrees:
                    term=I(0)
                    if base.lo>=0:
                        joint=enlarged.data(selected+(N,)*degree)
                        correction=k+(joint['eta']if family=='E'else 0)
                        restored=maximum(0,joint['ell']/d['C']-
                                           system.C**degree*correction)/(1-k)
                        term=falling_mass(rows,coefficients,degree,selected)*restored
                    degrees[degree][family][selected]=term;total+=term
                extra[family][selected]=total
    cp=mask(system.c_polarization)
    left=mask([c+F(side['left'])/row['H']for c,side,row in zip(system.cf,sides,rows)])
    right=mask([c+F(side['right'])/row['H']for c,side,row in zip(system.cf,sides,rows)])
    eq=mask([d+qi for d,qi in zip(system.ce,q)])
    ratio=max((d/e for d,e in zip(mask(system.ce),eq)if e),default=F(0))
    assert 0<=ratio<=1
    meanF={};meanQ={}
    for degree in mean_degrees:
        joint=enlarged.data((N,)*degree)
        fm=(2*falling_mass(rows,cp,degree)+falling_mass(rows,left,degree)+
            falling_mass(rows,right,degree))
        meanF[degree]=fm*joint['ell']
        qm=(1-ratio**degree)*falling_mass(rows,eq,degree)
        meanQ[degree]=2*qm*maximum(0,joint['ell']-joint['C']*joint['eta'])
    return dict(status='PASS_BETA_COARSE_FINITE_TAIL_GATES',beta=str(system.beta),
                pool_indices=pool,background_extra=extra,background_by_degree=degrees,
                mean_F_by_degree=meanF,mean_Q_by_degree=meanQ,
                mean_F=sum(meanF.values(),I(0)),mean_Q=sum(meanQ.values(),I(0)),
                minimum_selected_margin=minimum_base,maximum_empty_Q_ratio=ratio,
                worst_restoration={k:worst[k]for k in('h','M','chi','eps')})
