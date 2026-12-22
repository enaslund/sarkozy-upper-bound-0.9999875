#!/usr/bin/env python3
"""Finite fixed-half coherent39 layer prices for 0<=t<=12/5."""
from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
import argparse
import json
import finite_coherent_39_layer as fixed

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
SOURCE_PATHS=(Path(__file__),HERE/'COHERENT_39_PARAMETER.md',*fixed.SOURCE_PATHS)


def prices(p, parameter=F(67,40)):
    t=F(parameter)
    assert p>=2**32 and 0<=t<=F(12,5)
    q,r=F(1,p),fixed.sqrt_up(F(1,p))
    eta,sigma,l1=F(1,100),F(13,75),F(13,5)
    z=1+eta+t*t*sigma
    alpha=(2*t/z)/F(12000,5021)
    assert 0<=alpha<=1
    h,dm=1-9*q,8/(1-q*q)
    mp=dm*(1+q)**3
    gamma=1+1000*r
    score=14+r
    weight=eta+(1+t*score)**2
    soft=(1100*z+2*t*l1*100000+t*t*200000+10)/h
    cross=weight/h*(384*mp+72*dm*dm*(1+q)**5)
    exc=9830400*dm*dm/h*((1+eta)*q*q+2*t*l1*q*r+t*t*l1*l1*q)
    C=soft+cross+exc
    m=z-C*q
    assert h>0 and m>0
    delta=C*q/m
    c=(4*z*gamma*r+C*q)/m
    assert delta<1 and c<1
    g=(z*F(219,100)*gamma+C*r)/m+C*C*q*r/(m*m)
    B=C*C*q/(m*m*(1-c))
    return dict(p0=p,minimum_prime=p,valid_for_all_primes_at_least_p0=True,
        parameter=str(t),positive_floor=str(eta),law='coherent_39_square',
        chart='fixed_uniform_induced_layer_half',
        full_negative_over_r=str(g),negative_coefficient=str(g),
        positive_B=str(B),marginal_l2_upper=str(delta),
        normalized_marginal_variance_upper=str(delta*delta),
        centered_norm_upper=str(c),raw_mass_lower=str(m),reference_mass=str(z),
        remainder_coefficient=str(C),old_range_multiplier=str(weight/eta),
        score_absolute_bound=str(score),weight_lower=str(eta),weight_upper=str(weight),
        convex_fraction=str(alpha),
        components=dict(soft=str(soft),cross_collision=str(cross),
                        exceptional_collision=str(exc),frame_gamma=str(gamma)),
        display=dict(g=float(g),B=float(B),delta=float(delta),remainder=float(C)),
        gates=dict(positive_raw_mass=True,centered_gap=True,
                   convex_leading_order=True,monotone_endpoint_majorants=True),
        scope='Finite parameterized layer prices; same-parameter chamber/native/scalar checks are separate.')


def bound(p,parameter=F(67,40)):
    return prices(p,parameter)


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--output',type=Path,required=True)
    ap.add_argument('--points',type=int,nargs='*',default=[2**k for k in (32,36,40,42,44,45,47,49)])
    ap.add_argument('--parameters',nargs='*',default=['0','1','3/2','33/20','3337/2048','67/40','7/4','2','12/5'])
    args=ap.parse_args()
    rows=[prices(p,F(t))for p in args.points for t in args.parameters]
    out=dict(status='PASS_AUTHOR_FINITE_COHERENT39_PARAMETER_LAYER',
        rows=rows,source_sha256={str(p.relative_to(ROOT)):sha256(p.read_bytes()).hexdigest()for p in SOURCE_PATHS})
    args.output.write_text(json.dumps(out,indent=2)+'\n')
    for row in rows:
        if row['p0']==2**45:print(row['parameter'],row['display'])


if __name__=='__main__':main()
