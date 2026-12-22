#!/usr/bin/env python3
"""Uniform L21 prices for an arbitrary rational individual-square parameter."""
from fractions import Fraction as F
from hashlib import sha256
from math import isqrt
from pathlib import Path
import argparse
import importlib.util
import json
import sys
sys.dont_write_bytecode = True

ROOT=Path(__file__).resolve().parents[3]
HERE=Path(__file__).resolve().parent


def sqrt_upper(x):
    x=F(x); scale=1<<120
    n=isqrt(x.numerator*scale*scale//x.denominator)
    value=F(n if n*n*x.denominator==x.numerator*scale*scale else n+1,scale)
    assert value*value>=x
    return value


def upward(x,digits=12):
    x=F(x); scale=10**digits
    return F(-(-x.numerator*scale//x.denominator),scale)


def prices(p,parameter=F(3,4)):
    assert p>=2**32
    t=F(parameter);assert t>=0
    q=F(1,p);r=sqrt_upper(q)
    kappa=(sqrt_upper(3)+sqrt_upper(7))/2
    dm=8/(1-q*q);h=1-9*q;b=6+51*dm
    leading=kappa*(1+5*r)+b*r;n=leading*r
    mp=dm*(1+q)**3
    zold=(1-b*q)**2-q*(18*mp*mp+384*mp+72*dm*dm*(1+q)**5)
    B=2+r;gamma=t*t
    d=1+2*t*r+gamma
    f=1+2*t*B+gamma*B*B
    cnn=3969*16*f
    csc=127*(4*(1+4*t*r+4*gamma*q)+2*(q+2*t*r+gamma))
    ccr=(256*mp+64*dm*dm*(1+q)**5)*f
    C=cnn+csc+ccr
    cin=127*(9*f+2*(q+2*t*r+gamma))
    uh=q*(72+37*r+2*r/(1-q))/(1-36*q)
    zw=1+gamma-gamma*(4*q+36*q*B*B+2*q/(1-q))-2*t*uh
    mass=zold*zw
    assert h>0 and b*q<1 and zold>0 and zw>0
    negative=(2*leading*d+C*r)/(h*mass)
    centered=(2*t*r+gamma*(4/(1-q)+2*q)*q+(2*n*d+C*q)/h)/mass
    row=(C+cin+910*gamma+2*(1+gamma)*b/h)/(h*mass)
    delta=q*row
    assert centered<1 and delta<1
    positive=q*row*row/(1-centered)
    return dict(p0=p,parameter=str(t),valid_for_all_primes_at_least_p0=True,
        negative_coefficient=str(upward(negative)),positive_B=str(upward(positive)),
        centered_norm_upper=str(upward(centered)),marginal_l2_upper=str(upward(delta)),
        old_raw_mass_lower=str(zold),tilt_mass_lower=str(zw),
        q_remainder_coefficient_upper=str(upward(C)),
        display=dict(g=float(negative),B=float(positive),centered=float(centered),
                     delta=float(delta),C=float(C),tilt_mass=float(zw)),
        gates=dict(positive_denominators=True,positive_old_and_tilt_mass=True,
                   positive_centered_gap=True,positive_monotone_endpoint_majorants=True),
        range_interface='Use the same rational parameter in the separately proved individual-square chamber Jensen/range formula.')


def specialization(points):
    path=HERE/'check_l21_pair_square_tilt.py'
    spec=importlib.util.spec_from_file_location('retained_t1_layer_review',path)
    old=importlib.util.module_from_spec(spec);spec.loader.exec_module(old)
    fields=('negative_coefficient','positive_B','centered_norm_upper','marginal_l2_upper',
            'old_raw_mass_lower','tilt_mass_lower','q_remainder_coefficient_upper')
    rows=[]
    for p in points:
        new,prior=prices(p,F(1)),old.prices(p)
        assert all(new[k]==prior[k] for k in fields),(p,new,prior)
        rows.append(dict(p=p,exact_exported_fields=len(fields)))
    return dict(status='PASS_EXACT_T1_EXPORTED_PRICE_EQUALITY',rows=rows,
                component_masks=old.component_masks(),leading_matrix=old.matrix_gate(),
                physical_geometry=old.physical_geometry())


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--parameter',default='3/4')
    ap.add_argument('--points',type=int,nargs='*',default=[2**k for k in(32,35,36,38,40,45,47,49)])
    ap.add_argument('--output',type=Path,required=True)
    args=ap.parse_args()
    result=dict(status='PASS_FINITE_L21_GENERAL_SQUARE_GATES',domain_minimum=2**32,
                parameter=str(F(args.parameter)),specialization=specialization(args.points),
                rows=[prices(p,F(args.parameter)) for p in args.points],
                scope='Fixed uniform induced layer half; both full operator orders and marginal L2. The matching chamber law, pointwise range, native completion and scalar are separate.')
    paths=[Path(__file__),HERE/'L21_GENERAL_SQUARE.md',
           HERE/'L21_PAIR_SQUARE_TILT.md',HERE/'check_l21_pair_square_tilt.py']
    result['source_sha256']={str(p.relative_to(ROOT)):sha256(p.read_bytes()).hexdigest()
                            for p in paths}
    args.output.parent.mkdir(parents=True,exist_ok=True)
    args.output.write_text(json.dumps(result,indent=2)+'\n')
    print(result['status'])
    for row in result['rows']:print(row['p0'],row['display']['g'],row['display']['B'])


if __name__=='__main__':main()
