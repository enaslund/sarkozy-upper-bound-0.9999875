#!/usr/bin/env python3
"""Uniform full negative cap for the unchanged L20 root, using pin gaps."""
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from math import isqrt
from pathlib import Path
import argparse,json

HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[2]
SOURCE=ROOT/'research/advance_2026_10_24/local/l20_collision_balanced.json'
MINIMUM=2**24


def sqrt_upper(value):
    x=F(value);assert x>=0
    scale=10**30
    k=isqrt(x.numerator*scale*scale//x.denominator)
    if F(k*k,scale*scale)<x:k+=1
    out=F(k,scale);assert out*out>=x
    return out


@lru_cache(None)
def inherited_rows():
    data=json.loads(SOURCE.read_text())
    assert data['status']=='PASS_LOW_DOMAIN_LOCAL_AND_L20_GATES'
    assert data['variant']=='balanced_cyclic_collisions_96'
    return tuple(sorted(data['rows'],key=lambda x:x['p0']))


def upper(x):return F(x['hi']) if isinstance(x,dict) else F(x)


def prices(p):
    p=int(p);assert p>=MINIMUM
    source=max((row for row in inherited_rows() if row['p0']<=p),key=lambda row:row['p0'])
    rect=source['rectangular']
    a2=upper(rect['principal_singular_upper'])
    c0=upper(rect['pair_domain_gap']['centered_over_r'])
    z2=upper(rect['compressed_frame']['z_diagonal'])
    eps=upper(source['epsZ'])
    q=F(1,p);r=sqrt_upper(q);theta=(1-q)*(1-3*q)*(1-7*q)
    eta=11*r+2*q
    amin=(1-eta)*(1-eta-16*q)
    dk=sqrt_upper((5*q+34*q*r+11*q**3)/theta)+2*q
    da=((2+eta+16*q)*dk+15*q)/(1-q)
    angle=da/amin
    # These are all coefficients after division by the true r.
    A0=4*r+60*q*r*z2
    A1=2*r*(1+eta)**2+16*q*r
    X=8*q*(sqrt_upper(F(2,1-q))+1)+2*sqrt_upper(30)*q*(1+eta)*sqrt_upper(z2)
    alpha=max(A0,A1)+X+16*r*angle**2+4*r*(eta+angle)**2
    bb=64*r*(2+eta)
    bb_norm=64*q*(2+eta)
    positive_gap=amin*amin-bb_norm
    assert positive_gap>0
    ES=bb*bb*r/positive_gap
    G=a2*c0+alpha;D=c0*c0*r+bb;B=bb
    assert G>D
    soft=ES+G+B*B/(G-D)
    fac=4*sqrt_upper(1/(theta*(1-q)))
    dc=fac*(4*r+92*q);dp=sqrt_upper(15)*fac*r
    pin=256*r*(2*dc+dc*dc)+1024*r*(2*dp+dp*dp)
    multiple=F(24903680)*q*r/(1-q)
    half=(1-4*q)*(1-5*q)
    assert amin>0 and half>0 and 0<=eps<F(1,2)
    value=(soft+pin+multiple)/(half*(1-eps))
    return dict(p0=p,minimum_prime=p,source_p0=source['p0'],
        full_negative_over_r=value,negative_coefficient=value,
        positive_B=upper(source['positive_B']),old_negative=F(source['clean_g']),
        improves=value<F(source['clean_g']),unchanged_law=True,
        components=dict(a2=a2,c_over_r=c0,z_squared=z2,epsZ=eps,q=q,r_upper=r,
            eta=eta,a_lower=amin,a_defect=da,alpha_over_r=alpha,
            pin_norm_over_r=bb,positive_gap=positive_gap,positive_elimination_over_r=ES,
            protected_over_r=G,complement_over_r=D,cross_over_r=B,
            soft_over_r=soft,core_rectangle_defect=dc,private_rectangle_defect=dp,
            pin_remainder_over_r=pin,multiple_over_r=multiple,half_lower=half))


def jsonable(x):
    if isinstance(x,F):return str(x)
    if isinstance(x,dict):return {k:jsonable(v) for k,v in x.items()}
    if isinstance(x,(list,tuple)):return [jsonable(v) for v in x]
    return x


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--points',type=int,nargs='*')
    parser.add_argument('--output',type=Path,required=True)
    args=parser.parse_args()
    points=args.points or [row['p0'] for row in inherited_rows() if row['p0']>=MINIMUM]
    rows=[prices(p) for p in points]
    sources=[Path(__file__),HERE/'FINITE_COLLISION_GAP.md',HERE/'COLLISION_ACTIVE_PROJECTIONS.md',SOURCE,
        ROOT/'research/advance_2026_10_24/local/L20_RECTANGULAR_DOMAIN_GAP.md',
        ROOT/'research/advance_2026_10_24/local/L20_COLLISION_BALANCED.md',
        ROOT/'research/advance_2026_10_24/local/check_l20_collision_balanced.json']
    result=dict(status='PASS_FINITE_COLLISION_GAP_AUTHOR_GATES',domain_minimum=MINIMUM,
        scope='Same physical law and fixed induced half; only the full negative coefficient changes.',
        rows=jsonable(rows),source_sha256={str(p.relative_to(ROOT)):sha256(p.read_bytes()).hexdigest() for p in sources})
    args.output.write_text(json.dumps(result,indent=2)+'\n')
    for row in rows:print(row['p0'],float(row['old_negative']),float(row['full_negative_over_r']),row['improves'])


if __name__=='__main__':main()
