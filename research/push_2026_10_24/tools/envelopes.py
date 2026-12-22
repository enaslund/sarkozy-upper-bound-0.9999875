#!/usr/bin/env python3
"""Reconstruct H2's finite diagonal and coupling algebra using exact rationals.

These are abstract envelope certificates. The actual-marginal feature and
physical-placement hypotheses are explicit in ENVELOPES.md, not inferred
from finite array calculations.
"""
from fractions import Fraction as F
from itertools import product
from math import isqrt, prod
from pathlib import Path
import hashlib
import json

RHO = F(1,3150)
RHO_E = F(1,39903169)
ETA = 2*RHO/(1-RHO**2)
GF, GE = 1+3*RHO, 1+2*RHO_E
Z = F('1.000001')/(F('1.458')*F('.9720707'))
OPTIMIZED_FE = ('22305823/20000000','139517683/125000000',
                '334386149/500000000','892470707/1000000000',
                '669622607/500000000','178607543/200000000')


def sqrt_upper(q, denominator=10**25):
    q = F(q)
    n = isqrt((q*denominator**2).__floor__())
    if F(n*n,denominator**2) < q:
        n += 1
    assert F((n-1)**2,denominator**2) < q <= F(n*n,denominator**2)
    return F(n,denominator)


def general(n,m,enumerate_arrays=True):
    assert n>=1 and m>=0 and n+m in (2,4,6)
    k = sqrt_upper(Z**(2*n)*(2**n+1)/4)
    h = RHO/(1+RHO)
    j = (1+3*RHO)/(1+RHO)
    norm = GF**n*GE**m*k*(2*(1+ETA)**n-1)
    mass = k*(2*(3+j)**n*4**m+(2**n-2)*2**m-4*3**m*((j+h)**n-j**n))
    if enumerate_arrays:
        groups = {}
        for v in product(*([(0,1,3)]*n+[(0,1)]*m)):
            mask = tuple(x!=0 for x in v)
            weight = k if v == (1,)*n+(0,)*m else 2*k
            alpha2 = Z**(2*sum(mask[:n]))
            groups[mask] = groups.get(mask,F(0))+alpha2/weight
        assert all(s*groups[tuple(not t for t in v)]<=1 for v,s in groups.items())
        af, ap, ae, aep = (1,1+ETA,ETA,1,0),(ETA,1+ETA,1,0,1),(1,1,0),(1,0,1)
        diagonal_max = F(0)
        coupling_mass = F(0)
        cf, ce = (1,h,-1/(1+RHO),1,-j),(1,1,-2)
        df, de = (0,1,0,0,-1),(1,0,-1)
        for v in product(*([range(5)]*n+[range(3)]*m)):
            p1=prod(af[t] for t in v[:n])*prod(ae[t] for t in v[n:])
            p2=prod(ap[t] for t in v[:n])*prod(aep[t] for t in v[n:])
            diagonal_max=max(diagonal_max,k*(p1+p2-int(v==(1,)*n+(0,)*m)))
            coef=k*(2*prod(cf[t] for t in v[:n])*prod(ce[t] for t in v[n:])
                    -prod(df[t] for t in v[:n])*prod(de[t] for t in v[n:]))
            coupling_mass+=abs(coef)
        assert diagonal_max == k*(2*(1+ETA)**n-1)
        assert coupling_mass == mass
    return dict(n=n,m=m,k=str(k),kappa=str(norm),mass=str(mass),
                remainder=str((1+F('.001901'))**n*(1+F('.00032'))**m-1))


def mixed_pair(weights=None):
    x=F('.223124')
    original=weights is None
    weights=tuple(map(F,weights)) if weights is not None else tuple(x*t for t in (5,5,3,4,6,4))
    a,b,c,d,e,f=weights
    assert min(weights)>0
    slacks=(a-Z**2*(1/d+1/f),b-Z**2*(1/c+1/e))
    assert min(slacks)>=0
    weights=(weights[:2],weights[2:4],weights[4:])
    fdiag=((1,0,0,0,0),(0,1,0,0,0),(0,ETA,ETA,1,0))
    fc=((1,0,0,0,-1),(0,1,0,0,-1),
        (0,-1/(1+RHO),-1/(1+RHO),1,(1-RHO)/(1+RHO)))
    ec=((1,0,-1),(0,1,-1))
    diag=[[sum((weights[i][b]*fdiag[i][a] for i in range(3)),F(0))
           if b<2 else F(0) for b in range(3)]for a in range(5)]
    fp=(2,1,0,4,3);e0=(0,2,1);e1=(2,1,0)
    two={};four={}
    for a,b in product(range(5),range(3)):
        # Push the array forward by each physical/chart permutation.
        for target in ((a,b),(fp[a],e0[b])):
            two[target]=two.get(target,F(0))+diag[a][b]/2
        for target in ((a,b),(fp[a],e0[b]),(a,e1[b]),(fp[a],e1[e0[b]])):
            four[target]=four.get(target,F(0))+diag[a][b]/4
    if original:
        assert max(two.values()) == x*(3+6*ETA)
        assert max(four.values()) == x*(F(5,2)+4*ETA)
    collected=sum((abs(sum((weights[i][j]*fc[i][a]*ec[j][b]
                           for i in range(3) for j in range(2)),F(0)))
                   for a,b in product(range(5),range(3))),F(0))
    if original:
        assert collected == x*(88-8/(1+RHO))
    return dict(kappa=str(GF*GE*max(two.values())),
                invariant_kappa=str(GF*GE*max(four.values())),mass=str(collected),
                weights=[str(v) for row in weights for v in row],
                schur_slacks=list(map(str,slacks)),
                remainder=str((1+F('.001901'))*(1+F('.00032'))-1))


def compute():
    rows=[general(n,d-n)for d in (2,4,6) for n in range(1,d+1)]
    fe=mixed_pair()
    assert F(fe['kappa'])<F('.670861') and F(fe['invariant_kappa'])<F('.558909')
    assert F(fe['mass'])<F('17.851')
    return dict(status='PASS_EXACT_ABSTRACT_ENVELOPES',general=rows,mixed=fe,
                optimized_mixed=mixed_pair(OPTIMIZED_FE),
                scope='Exact Schur gates, reflected diagonals and collected coupling coefficients; actual-feature and outside-law hypotheses remain explicit.')


if __name__=='__main__':
    result=compute()
    result['script_sha256']=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    output=Path(__file__).resolve().parents[1]/'verification/envelopes.json'
    output.parent.mkdir(exist_ok=True)
    output.write_text(json.dumps(result,indent=2)+'\n')
    print(result['status'],len(result['general']),'general rows and one FE row')
