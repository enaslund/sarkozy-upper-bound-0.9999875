#!/usr/bin/env python3
"""Same-sign reflected coupling orbits for one folded-error coupon.

This extends the individually fixed-symbol mass. It keeps an explicit
physical E type word until after the simultaneous reflection is applied.
No independent reflection in each tensor coordinate is used.
"""
from fractions import Fraction as F
from itertools import permutations,product
from pathlib import Path
import argparse,json,sys
sys.dont_write_bytecode=True
from invariant_error_mass import collected,certify as fixed_mass


def acted(symbol,p):
    if isinstance(symbol,int):return p[symbol]if symbol<3 else symbol
    if symbol==('J',):return symbol
    assert symbol[0]=='M'
    return ('M',p[symbol[1]],p[symbol[2]])


def ordered_e(coefficients):
    """Split orbit sums uniformly among their actual ordered E words."""
    result={}
    for(f,e),c in coefficients.items():
        words=set(permutations(e))
        for word in words:result[f,word]=result.get((f,word),F(0))+c/len(words)
    return result


def invariant_mass(coefficients,types,cut=3):
    p0,p1=(2,1,0),(1,0,2)
    if cut==1:p0,p1=p1,p0
    assert cut in(1,3)
    total=F(0)
    for(f,e),c in coefficients.items():
        image=(f,tuple(acted(s,p1 if t else p0)for s,t in zip(e,types)))
        other=coefficients.get(image,F(0))
        if c*other>0:total+=min(abs(c),abs(other))
    return total


def e_coefficients(row):
    m,k=row['m'],row['E1_count'];a=m-k
    weights={tuple(v):F(w)for v,w in zip(row['labels'],row['weights'])}
    result={}
    for e in product((0,1),repeat=m):
        w=weights[sum(e[:a]),sum(e[a:])]
        for mask in product((0,1),repeat=m):
            key=((),tuple(e[i]if mask[i]else 3 for i in range(m)))
            result[key]=result.get(key,F(0))+w*(-1)**(m-sum(mask))
    return result


def certify(row,Q=None):
    family=row.get('envelope_family')
    if family=='E-type-averaged-full-background':
        values=[certify(c,Q)for c in row['classes']]
        weights=list(map(F,row['class_probabilities']))
        mass=sum((w*F(v['mass'])for w,v in zip(weights,values)),F(0))
        available=sum((w*F(v['one_delta_invariant_mass'])for w,v in zip(weights,values)),F(0))
        assert mass==F(row['mass'])
        return dict(status='PASS_INVARIANT_REFLECTION_ORBIT_MASS',n=0,m=row['m'],
            mass=str(mass),one_delta_invariant_mass=str(available),classes=values,
            retained_folded_tags=2)
    if family=='E-type-full-background':
        coefficients=e_coefficients(row);m,k=row['m'],row['E1_count']
        types=(0,)*(m-k)+(1,)*k
        by_cut={str(cut):invariant_mass(coefficients,types,cut)for cut in(1,3)}
        mass=sum(map(abs,coefficients.values()),F(0));assert mass==F(row['mass'])
        available=sum(by_cut.values(),F(0));assert 0<=available<=2*mass
        return dict(status='PASS_INVARIANT_REFLECTION_ORBIT_MASS',n=0,m=m,E1_count=k,
            mass=str(mass),one_delta_invariant_mass=str(available),
            by_cut={k:str(v)for k,v in by_cut.items()},retained_folded_tags=2)
    n,m,compressed=collected(row,Q)
    coefficients=ordered_e(compressed)
    mass=sum(map(abs,coefficients.values()),F(0));assert mass==F(row['mass'])
    available=F(1,2**(n-1))*sum((invariant_mass(coefficients,types)
        for types in product((0,1),repeat=m)),F(0))/2**m
    old=F(fixed_mass(row,Q)['one_cut_invariant_mass'])
    assert 0<=old<=available<=mass
    return dict(status='PASS_INVARIANT_REFLECTION_ORBIT_MASS',n=n,m=m,
        mass=str(mass),fixed_symbol_mass=str(old),one_delta_invariant_mass=str(available),
        retained_folded_tags=1,physical_E_words=2**m,aligned_F_fraction=str(F(1,2**(n-1))))


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--bundle',type=Path,required=True)
    p.add_argument('--output',type=Path,required=True);a=p.parse_args()
    bundle=json.loads(a.bundle.read_text());rows={}
    for name,row in bundle['pairs'].items():rows[name]=certify(row)
    for name,row in bundle['general'].items():
        if row['n']:rows[name]=certify(row)
    for name,row in bundle.get('E_only',{}).items():rows[name]=certify(row)
    result=dict(status='PASS_INVARIANT_REFLECTION_ORBIT_MASS_BUNDLE',rows=rows)
    a.output.write_text(json.dumps(result,indent=2)+'\n')
    print(result['status'],[(k,float(F(v['one_delta_invariant_mass'])/F(v['mass'])))for k,v in rows.items()],flush=True)
