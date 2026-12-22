#!/usr/bin/env python3
"""Finite layer prices with the unweighted N tensor N coefficient retained."""
from fractions import Fraction as F
from hashlib import sha256
from math import isqrt
from pathlib import Path
import argparse
import json

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]


def sqrt_upper(x):
    x=F(x);d=1<<120;n=isqrt(x.numerator*d*d//x.denominator)
    z=F(n+(n*n*x.denominator!=x.numerator*d*d),d)
    assert z*z>=x
    return z


def up(x,digits=12):
    x=F(x);d=10**digits
    return F(-(-x.numerator*d//x.denominator),d)


def prices(p,parameter=F(1)):
    assert p>=2**30
    t=F(parameter);assert t>=0
    q=F(1,p);r=sqrt_upper(q)
    k=(sqrt_upper(3)+sqrt_upper(7))/2
    dm=8/(1-q*q);h=1-9*q;b=6+51*dm
    leading=k*(1+5*r)+b*r;n=r*leading
    mp=dm*(1+q)**3
    zold=(1-b*q)**2-q*(18*mp*mp+384*mp+72*dm*dm*(1+q)**5)
    B=2+r;gamma=t*t;d=1+2*t*r+gamma
    f=1+2*t*B+gamma*B*B
    cnn=leading*leading+3969*16*(2*t*B+gamma*B*B)
    c0=128*mp+8*dm*dm*(1+q)**5
    csc=c0+127*(20*t*r+16*gamma*q+2*gamma)
    ccr=(256*mp+64*dm*dm*(1+q)**5)*f
    C=cnn+csc+ccr
    cin=127*(9*f+2*(q+2*t*r+gamma))
    uh=q*(72+37*r+2*r/(1-q))/(1-36*q)
    zw=1+gamma-gamma*(4*q+36*q*B*B+2*q/(1-q))-2*t*uh
    mass=zold*zw
    assert min(h,zold,zw,mass)>0 and b*q<1
    negative=(2*leading*d+C*r)/(h*mass)
    centered=(2*t*r+gamma*(4/(1-q)+2*q)*q+(2*n*d+C*q)/h)/mass
    row=(C+cin+910*gamma+2*(1+gamma)*b/h)/(h*mass)
    delta=q*row
    assert centered<1 and delta<1 and negative*r<1
    positive=q*row*row/(1-centered)
    old_cnn=3969*16*f
    old_csc=127*(4*(1+4*t*r+4*gamma*q)+2*(q+2*t*r+gamma))
    saving=old_cnn+old_csc-cnn-csc
    assert saving==3969*16-leading*leading+127*(4+2*q)-c0
    assert saving>0
    return dict(p0=p,parameter=str(t),valid_for_all_primes_at_least_p0=True,
        negative_coefficient=str(up(negative)),positive_B=str(up(positive)),
        centered_norm_upper=str(up(centered)),marginal_l2_upper=str(up(delta)),
        old_raw_mass_lower=str(zold),tilt_mass_lower=str(zw),
        q_remainder_coefficient_upper=str(up(C)),
        coefficient_saving_lower=str(F(saving.numerator//saving.denominator)),
        display=dict(g=float(negative),B=float(positive),centered=float(centered),
            delta=float(delta),C=float(C),saving=float(saving)),
        gates=dict(positive_denominators=True,positive_old_and_tilt_mass=True,
            positive_centered_gap=True,tensor_negative_domain=True,
            monotone_endpoint_majorants=True),
        scope='Layer cut for the unchanged individual average-of-squares law. Requires matching chamber/native/restoration certification.')


def main():
    ap=argparse.ArgumentParser();ap.add_argument('--output',type=Path,required=True)
    ap.add_argument('--points',nargs='*',type=int,default=[2**k for k in range(30,46)])
    ap.add_argument('--parameters',nargs='*',default=['1/2','3/4','1'])
    args=ap.parse_args()
    rows=[prices(p,F(t))for p in args.points for t in args.parameters]
    paths=[Path(__file__),HERE/'L21_CONSTANT_RESUMMATION.md',
        ROOT/'research/further_2026_10_25/local/L21_PAIR_SQUARE_TILT.md',
        ROOT/'research/further_2026_10_25/local/L21_GENERAL_SQUARE.md']
    out=dict(status='PASS_FINITE_L21_CONSTANT_RESUMMATION_GATES',domain_minimum=2**30,
        rows=rows,source_sha256={str(p.relative_to(ROOT)):sha256(p.read_bytes()).hexdigest()for p in paths})
    args.output.write_text(json.dumps(out,indent=2)+'\n')
    for row in rows:
        if row['p0']in(2**30,2**32,2**34,2**35,2**36):
            print(row['p0'],row['parameter'],row['display']['g'],row['display']['B'])


if __name__=='__main__':main()
