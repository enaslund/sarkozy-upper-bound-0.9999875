#!/usr/bin/env python3
"""The existing beta restoration proof with individual selected caps."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations_with_replacement
from math import prod
from beta_restoration import RestorationBeta
from restoration import I,restore,maximum


class RestorationProductCaps(RestorationBeta):
    def __init__(self,rows,C,R,beta=2,*,caps):
        super().__init__(rows,C,R,beta)
        self.caps=list(map(I,caps))
        assert len(self.caps)==len(self.rows)
        assert all(1<=cap.lo<=cap.hi<=self.C.hi for cap in self.caps)

    def cap(self,selected):
        return prod((self.caps[i]for i in selected),start=I(1))

    @lru_cache(maxsize=None)
    def data(self,selected):
        assert selected and tuple(sorted(selected))==selected
        rows=[self.rows[i]for i in selected]
        h=prod(1+r['h']for r in rows)-1
        chi=prod(1+r['chi']for r in rows)-1
        M=prod(r['M']for r in rows)
        cap=self.cap(selected)
        return dict(C=cap,ell=restore(cap,h,M,chi),
            eta=prod(1+r['eps']for r in rows)-1,
            kf=max(r['kf']for r in rows),ke=max(r['ke']for r in rows))

    def background_extra(self,selected,family,background_degrees=(1,2),aligned=False):
        data=self.data(selected);k=data['kf'if family=='F'else'ke']
        coefficients=self.cf if family=='F'else self.ce
        total=I(0)
        for background in self.multisets(background_degrees):
            weight=self.choice_weight(selected,background,coefficients)
            if not weight:continue
            joint=self.data(tuple(sorted(selected+background)))
            cap=self.cap(background)
            if family=='F':
                lower=maximum(0,joint['ell']/data['C']-k*cap)/(1-k)
            elif aligned:
                lower=maximum(0,joint['ell']/data['C']-cap*(joint['eta']+k))/(1-k)
            else:
                lower=2**len(background)*maximum(0,
                    joint['ell']/(2**(len(selected)+len(background)-1)*data['C'])-
                    cap*(joint['eta']+k))/(1-k)
            total+=weight*lower
        return total


def tail_coupon(system,sides,q,*,background_degrees=(3,4),mean_degrees=(5,6),pool=None):
    """Finite late-pool coupon, with its worst individual product cap."""
    from coarse_tail_coupons import falling_mass
    assert isinstance(system,RestorationProductCaps)
    rows=system.rows;N=len(rows);pool=tuple(range(N))if pool is None else tuple(pool)
    assert pool and len(set(pool))==len(pool)and min(pool)>=0 and max(pool)<N
    assert len(sides)==len(q)==N and all(F(x)>=0 for x in q)
    assert all(F(s['left'])>=0 and F(s['right'])>=0 for s in sides)
    assert tuple(sorted(set(background_degrees)))==tuple(background_degrees)
    assert tuple(sorted(set(mean_degrees)))==tuple(mean_degrees)
    assert set(background_degrees)<={3,4}and set(mean_degrees)<={5,6}
    poolset=set(pool);mask=lambda values:[v if i in poolset else F(0)for i,v in enumerate(values)]
    worst=dict(rows[0],vD=F(0),H=F(1),starts=F(0))
    for key in('h','M','chi','eps','kf','ke'):worst[key]=max(rows[i][key]for i in pool)
    poolcap=I(max(system.caps[i].lo for i in pool),max(system.caps[i].hi for i in pool))
    coarse=RestorationProductCaps([*rows,worst],system.C,system.R,system.beta,
                                 caps=[*system.caps,poolcap])
    extra={'F':{},'E':{}};bydegree={d:{'F':{},'E':{}}for d in background_degrees}
    minimum={'F':None,'E':None}
    for size in(1,2):
        for selected in combinations_with_replacement(range(N),size):
            data=system.data(selected)
            for family,coefficients in(('F',mask(system.cf)),('E',mask(system.ce))):
                k=data['kf'if family=='F'else'ke']
                base=(data['ell']/data['C']-k-(data['eta']if family=='E'else 0))/(1-k)-system.R
                minimum[family]=base.lo if minimum[family]is None else min(minimum[family],base.lo)
                total=I(0)
                for degree in background_degrees:
                    term=I(0)
                    if base.lo>=0:
                        joined=coarse.data(selected+(N,)*degree)
                        correction=k+(joined['eta']if family=='E'else 0)
                        lower=maximum(0,joined['ell']/data['C']-poolcap**degree*correction)/(1-k)
                        term=falling_mass(rows,coefficients,degree,selected)*lower
                    bydegree[degree][family][selected]=term;total+=term
                extra[family][selected]=total
    cp=mask(system.c_polarization)
    left=mask([c+F(s['left'])/r['H']for c,s,r in zip(system.cf,sides,rows)])
    right=mask([c+F(s['right'])/r['H']for c,s,r in zip(system.cf,sides,rows)])
    eq=mask([c+F(qi)for c,qi in zip(system.ce,q)])
    ratio=max((c/e for c,e in zip(mask(system.ce),eq)if e),default=F(0))
    assert 0<=ratio<=1
    mf={};mq={}
    for degree in mean_degrees:
        data=coarse.data((N,)*degree)
        mf[degree]=data['ell']*(2*falling_mass(rows,cp,degree)+
            falling_mass(rows,left,degree)+falling_mass(rows,right,degree))
        mq[degree]=2*(1-ratio**degree)*falling_mass(rows,eq,degree)*\
            maximum(0,data['ell']-data['C']*data['eta'])
    return dict(status='PASS_PIECE_CAP_COARSE_FINITE_TAIL_GATES',beta=str(system.beta),
        pool_indices=pool,background_extra=extra,background_by_degree=bydegree,
        mean_F_by_degree=mf,mean_Q_by_degree=mq,
        mean_F=sum(mf.values(),I(0)),mean_Q=sum(mq.values(),I(0)),
        minimum_selected_margin=minimum,maximum_empty_Q_ratio=ratio,
        worst_restoration={k:worst[k]for k in('h','M','chi','eps')},pool_cap=poolcap)
