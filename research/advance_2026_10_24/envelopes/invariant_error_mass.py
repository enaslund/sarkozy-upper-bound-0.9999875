#!/usr/bin/env python3
"""Conservative one-cut-invariant mass in F-containing positive envelopes.

Reconstructs collected coupling coefficients independently of the norm
arrays. Only all-F1/all-F2 placements are retained. An E constant
coupling is always invariant; M11 and M22 each qualify for exactly one
of the two equally priced E types. No off-diagonal matrix unit qualifies.
"""
from fractions import Fraction as F
from itertools import product
from math import factorial
from pathlib import Path
import argparse,json,sys
sys.dont_write_bytecode=True
from envelope_domain import feature_bounds,ROOT,AREA
sys.path.insert(0,str(ROOT/'research/continuation_2026_10_24/envelopes'))
from auxiliary_quartic import polynomial,orbit_size


def collected(row,Q=None):
    """Return {(F coupling tuple,E coupling tuple): exact coefficient}."""
    Q=int(Q or row['Q']);rho=F(feature_bounds(Q)['rho_pair'])
    fc=((1,0,0,0,0,-1),(0,1,0,0,0,-1),(0,0,1,0,0,-1),
        (0,-1/(1+rho),-1/(1+rho),1,0,(1-rho)/(1+rho)),
        (-1/(1+rho),-1/(1+rho),0,0,1,(1-rho)/(1+rho)))
    ec=((1,0,0,-1),(0,1,0,-1),(0,0,1,-1))
    out={}
    def add(key,value):out[key]=out.get(key,F(0))+value
    family=row.get('envelope_family')
    if family=='four-fold-singleton-block-higher':
        n,m=4,0;labels=list(product(range(5),repeat=4))
        def f(i,j):
            if i<3 and j<3:return {('M',i,j):F(1),('J',):F(-1)}
            assert i==j and i in(3,4)
            a,b=(1,2)if i==3 else(0,1)
            return {('P',a,b):F(1),('M',a,a):-1/(1+rho),
                    ('M',b,b):-1/(1+rho),('J',):(1-rho)/(1+rho)}
        for group,w in zip(row['F_groups'],map(F,row['weights'])):
            for var in group:
                i,j=row['F_entries'][var]
                for a,b in((i,j),)if i==j else((i,j),(j,i)):
                    x,y=labels[a],labels[b]
                    for choices in product(*(tuple(f(u,v).items())for u,v in zip(x,y))):
                        fw=tuple(k for k,v in choices);value=w
                        for k,v in choices:value*=v
                        add((fw,()),value)
        return n,m,out
    if family=='three-fold-singleton-block-higher':
        n,m=3,1;labels=list(product(range(5),repeat=3))
        def f(i,j):
            if i<3 and j<3:return {('M',i,j):F(1),('J',):F(-1)}
            assert i==j and i in(3,4)
            a,b=(1,2)if i==3 else(0,1)
            return {('P',a,b):F(1),('M',a,a):-1/(1+rho),
                    ('M',b,b):-1/(1+rho),('J',):(1-rho)/(1+rho)}
        for(word,group),w in zip(row['variables'],map(F,row['weights'])):
            for var in row['F_groups'][group]:
                i,j=row['F_entries'][var]
                for a,b in((i,j),)if i==j else((i,j),(j,i)):
                    x,y=labels[a],labels[b]
                    for choices in product(*(tuple(f(u,v).items())for u,v in zip(x,y))):
                        fw=tuple(k for k,v in choices);value=w
                        for k,v in choices:value*=v
                        for e,sgn in((word,1),(3,-1)):add((fw,(e,)),value*sgn)
        return n,m,out
    if family=='two-fold-singleton-block-higher':
        n=m=2;labels=list(product(range(5),repeat=2))
        def f(i,j):
            if i<3 and j<3:return {('M',i,j):F(1),('J',):F(-1)}
            assert i==j and i in(3,4)
            a,b=(1,2)if i==3 else(0,1)
            return {('P',a,b):F(1),('M',a,a):-1/(1+rho),
                    ('M',b,b):-1/(1+rho),('J',):(1-rho)/(1+rho)}
        for(word,group),w in zip(row['variables'],map(F,row['weights'])):
            ew=row['E_words'][word]
            for var in row['F_groups'][group]:
                i,j=row['F_pair_variables'][var]
                for a,b in((i,j),)if i==j else((i,j),(j,i)):
                    x,y=labels[a],labels[b]
                    for(u,c),(v,d)in product(f(x[0],y[0]).items(),f(x[1],y[1]).items()):
                        for e,z in polynomial([ec[k]for k in ew]).items():
                            add(((u,v),e),w*c*d*z*orbit_size(ew))
        return n,m,out
    if family=='singleton-block-higher':
        n,m=1,int(row['m'])
        def f(i,j):
            if i<3 and j<3:return {('M',i,j):F(1),('J',):F(-1)}
            assert i==j and i in(3,4)
            a,b=(1,2)if i==3 else(0,1)
            return {('P',a,b):F(1),('M',a,a):-1/(1+rho),
                    ('M',b,b):-1/(1+rho),('J',):(1-rho)/(1+rho)}
        for(word,var),w in zip(row['variables'],map(F,row['weights'])):
            i,j=row['F_variables'][var];eword=row['E_words'][word]
            for a,b in((i,j),)if i==j else((i,j),(j,i)):
                for key,c in f(a,b).items():
                    for e,d in polynomial([ec[k]for k in eword]).items():
                        add(((key,),e),w*c*d*orbit_size(eword))
        return n,m,out
    if family=='singleton-block-PSD':
        kind=row['kind'];n,m=(2,0)if kind=='FF'else(1,1)
        labels=list(product(range(5),range(5 if kind=='FF'else 3)))
        def f(i,j):
            if i<3 and j<3:return {('M',i,j):F(1),('J',):F(-1)}
            assert i==j and i in(3,4)
            a,b=(1,2)if i==3 else(0,1)
            return {('P',a,b):F(1),('M',a,a):-1/(1+rho),
                    ('M',b,b):-1/(1+rho),('J',):(1-rho)/(1+rho)}
        def e(i,j):return {('M',i,j):F(1),('J',):F(-1)}
        for(i,j),w in zip(row['variables'],map(F,row['weights'])):
            for a,b in((i,j),)if i==j else((i,j),(j,i)):
                left,right=labels[a],labels[b]
                for(x,c),(y,d)in product(f(left[0],right[0]).items(),
                    (f if kind=='FF'else e)(left[1],right[1]).items()):
                    key=((x,y),())if kind=='FF'else((x,),(y,))
                    add(key,w*c*d)
        return n,m,out
    if 'kind'in row:
        kind=row['kind'];n,m=(2,0)if kind=='FF'else(1,1)
        labels=[tuple(v)for v in row['labels']]
        w=dict(zip(labels,map(F,row['weights'])))
        for i,j in product(range(5),range(5)if kind=='FF'else range(2)):
            weight=w[tuple(sorted((i,j)))if kind=='FF'else(i,j)]
            for a,c in enumerate(fc[i]):
                for b,d in enumerate(fc[j]if kind=='FF'else ec[j]):
                    if not c*d:continue
                    key=((a,b),())if kind=='FF'else((a,),(b,))
                    add(key,weight*c*d)
        return n,m,out
    n,m=int(row['n']),int(row['m']);assert n>=1
    for(lf,le),w in zip(row['labels'],map(F,row['weights'])):
        if not w:continue
        pf=polynomial([fc[i]for i in lf]);pe=polynomial([ec[i]for i in le])
        mult=orbit_size(lf)*orbit_size(le)
        for(of,cf),(oe,ce)in product(pf.items(),pe.items()):add((of,oe),w*cf*ce*mult)
    return n,m,out


def certify(row,Q=None):
    n,m,coefficients=collected(row,Q)
    mass=sum(map(abs,coefficients.values()),F(0))
    assert mass==F(row['mass']),(n,m,'collected mass mismatch')
    def probability(word):
        value=F(1)
        for symbol in word:
            if symbol==3 or symbol==('J',):continue
            if symbol in(1,2,('M',1,1),('M',2,2)):value/=2
            else:return F(0)
        return value
    aligned=F(1,2**(n-1))
    available=aligned*sum((abs(c)*probability(e)for(f,e),c in coefficients.items()),F(0))
    assert 0<=available<=mass
    return dict(status='PASS_ONE_CUT_INVARIANT_COUPLING_MASS',n=n,m=m,
        mass=str(mass),one_cut_invariant_mass=str(available),
        aligned_F_fraction=str(aligned),
        scope='Exactly one total folded difference and fully invariant positive outside background; identical slot tests. Generic restoration and matching errors are unchanged.')


def symmetric_price(source):
    """Chosen per-tag symmetric price at the native source exponent."""
    from low_domain import folded_bounds
    GRID=10**30
    up=lambda x:F(-((-F(x)*GRID).__floor__()),GRID)
    rows=[]
    for piece in source['middle']['pieces']:
        X=int(piece['X']);w=piece['local']['weights']
        coefficient=up(folded_bounds(X)['symmetric_coefficient'].hi)
        i4=F(piece['degree_charges'][2]['hi'])
        value=up((F(w['vD'])+F(w['vS']))*coefficient*i4)
        rows.append(dict(X=X,coefficient=str(coefficient),price=str(value)))
    total=sum((F(row['price'])for row in rows),F(0))
    sharp=F(source['middle']['sharp']['hi'])/2
    assert 0<=total<=sharp
    return dict(status='PASS_FOLDED_SYMMETRIC_PRICE',rows=rows,
        symmetric_per_tag=str(total),sharp_per_tag=str(sharp),
        one_delta_price_saving=str(sharp-total))


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--bundle',type=Path,required=True)
    p.add_argument('--source',type=Path)
    p.add_argument('--output',type=Path,required=True)
    a=p.parse_args();bundle=json.loads(a.bundle.read_text())
    rows={kind:certify(row)for kind,row in bundle['pairs'].items()}
    rows.update({key:certify(row)for key,row in bundle['general'].items()if row['n']})
    out=dict(status='PASS_INVARIANT_ERROR_MASS',rows=rows)
    if a.source:out['folded_price']=symmetric_price(json.loads(a.source.read_text()))
    a.output.write_text(json.dumps(out,indent=2)+'\n')
    print(out['status'],[(k,float(F(v['one_cut_invariant_mass'])/F(v['mass'])))for k,v in rows.items()])
