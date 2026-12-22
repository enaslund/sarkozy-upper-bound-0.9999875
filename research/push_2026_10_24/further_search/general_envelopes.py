#!/usr/bin/env python3
"""Reduce nonexceptional-mask weights without increasing the reflected cap."""
from fractions import Fraction as F
from itertools import product
from math import prod


def improve(env,n,m,enumerate_masks=True):
    old=env.general(n,m,False)
    k=F(old['k'])
    lam=env.sqrt_upper(F(2**n,2**n+1))
    active=[(0,1,3)]*n+[(0,1)]*m
    exceptional=(True,)*n+(False,)*m
    opposite=tuple(not v for v in exceptional)
    if enumerate_masks:
        groups={}
        for v in product(*active):
            mask=tuple(x!=0 for x in v)
            weight=k if v==(1,)*n+(0,)*m else 2*k if mask in (exceptional,opposite) else 2*k*lam
            alpha2=env.Z**(2*sum(mask[:n]))
            groups[mask]=groups.get(mask,F(0))+alpha2/weight
        assert all(t*groups[tuple(not x for x in mask)]<=1 for mask,t in groups.items())
    h=env.RHO/(1+env.RHO)
    j=(1+3*env.RHO)/(1+env.RHO)
    cf=(1,h,-1/(1+env.RHO),1,-j)
    leaf=(0,h,-1/(1+env.RHO),1,-2*h)
    c0f=(1,0,0,0,-1);c1f=(0,1,0,0,-1)
    ce=(1,1,-2);c0e=(1,0,-1);c1e=(0,1,-1)
    af=(1,1+env.ETA,env.ETA,1,0);lf=(0,1+env.ETA,env.ETA,1,0)
    pf=(1,0,0,0,0);ae=(1,1,0);p0e=(1,0,0);p1e=(0,1,0)
    fp=(2,1,0,4,3);ep=(0,2,1)
    mass=F(0);maximum=F(0)
    for v in product(*([range(5)]*n+[range(3)]*m)):
        def mono(f,e,vv=v):
            return prod(f[x] for x in vv[:n])*prod(e[x] for x in vv[n:])
        coef=2*k*lam*mono(cf,ce)+2*k*(1-lam)*(mono(leaf,c0e)+mono(c0f,c1e))-k*mono(c1f,c0e)
        mass+=abs(coef)
        vr=tuple(fp[x] for x in v[:n])+tuple(ep[x] for x in v[n:])
        d=k*lam*(mono(af,ae)+mono(af,ae,vr))+k*(1-lam)*(mono(lf,p0e)+mono(lf,p0e,vr)+mono(pf,p1e)+mono(pf,p1e,vr))-k*int(v==(1,)*n+(0,)*m)
        assert d>=0
        maximum=max(maximum,d)
    assert maximum == k*(2*(1+env.ETA)**n-1)
    assert mass < F(old['mass'])
    return dict(**{key:value for key,value in old.items() if key!='mass'},
                mass=str(mass),old_mass=old['mass'],lambda_mask=str(lam))
