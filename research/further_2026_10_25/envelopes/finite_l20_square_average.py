#!/usr/bin/env python3
"""Separate finite chamber prices for (1+u average H_j)^2.

The frozen individual-square proof and its producer are read-only inputs.
No layer price or global selection is inferred by this module.
"""
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
import argparse
import json
import sys
sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
sys.path.insert(0,str(HERE))
import finite_l20_average_square as OLD
I=OLD.I


@lru_cache(None)
def inputs(p):
    x=OLD.inputs(p);q=x['q'];r=x['r'];h=x['h']
    rec=OLD.rect.rectangular_bound(p)
    z=rec['compressed_frame']['z_diagonal'].sqrt()
    pz=1/I.of(15*(1-q)).sqrt()+r*x['Rz']+q*z
    pw=r*x['Rw']+q;pv=r*x['Rv']+q
    pe=1/I.of(1-q).sqrt()+r*x['Re']+q
    ar=r*(1+x['centered_pair_multiplier_error'])+q*x['a_norm']
    T=I.of(30).sqrt()*pz*pv+2*pw*pe
    mixed01=(ar+T+x['N']/r)**2
    mixed02=4096*x['a_upper']*q/x['theta']
    D=OLD.old.certify(p)['collision']
    raw=(x['square_soft']/3+F(2,9)*(mixed02+2*mixed01))/h
    raw+=((2+r)**2-F(1,3))*D+x['spike_mass']/(h*q)
    error=raw/(1-x['old_normalizer_error'])
    return dict(base=x,pZ=pz,pW=pw,pV=pv,pE=pe,Araw=ar,T=T,
                mixed01_soft=mixed01,mixed02_soft=mixed02,
                quadratic_raw=raw,quadratic_error=error)


def bound(p,parameter=F(7,4)):
    extra=inputs(p);x=extra['base'];u=F(parameter);assert u>=0
    q=x['q'];r=x['r'];eps=x['old_normalizer_error']
    e=extra['quadratic_error'];s=1+u*u/3;lam=2*u/s
    normal=s-2*u*x['mean_linear']-u*u*e
    assert normal.lo>0 and (u*x['conditional_linear']).lt(1)
    d=(s*x['old_variance'].sqrt()+2*u*x['linear_centered_row']+u*u*e)/normal
    raw_normal=(1-eps)*normal
    loss=s*x['base_raw']+2*u*x['linear_raw']+u*u*extra['quadratic_raw']
    g=OLD.negative_coefficient(lam)
    lower=(s*g*r*x['frame']+loss)/raw_normal
    center=(s*(I.of(30).sqrt()+lam/3)*r*x['frame']+loss+
            s*(x['base_absolute_raw']-x['base_raw']))/raw_normal
    assert center.lt(1) and d.lt(1)
    full=lower+d*d/(1+lower)
    result=dict(status='PROVED_FINITE_SQUARE_AVERAGE_CHAMBER_BOUND',
        p=p,parameter=u,quadratic_baseline=F(1,3),effective_strength=lam,
        ideal_negative=g,normalizer_lower=normal,centered_negative=lower,
        centered_norm=center,full_negative_over_r=full/r,
        positive_B=d*d/(q*(1-center)),single_variance=d*d,marginal_l2=d,
        range_multiplier=(1+u*x['score_bound'])**2/(1-u*x['conditional_linear'])**2,
        inputs=extra,scope='Chamber and changed marginal bounds only; layer and native/global gates are separate.')
    return result


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--points',type=int,nargs='*',default=[2**36,2**40,2**45,2**47])
    ap.add_argument('--parameters',nargs='*',default=['3/4','1','5/4','51/40','3/2','7/4','2'])
    ap.add_argument('--output',type=Path,required=True)
    args=ap.parse_args();rows=[]
    for p in args.points:
        choices=[bound(p,F(t))for t in args.parameters]
        best=min(choices,key=lambda z:z['full_negative_over_r'].hi)
        print(p,str(best['parameter']),float(best['full_negative_over_r'].hi),
              float(best['positive_B'].hi),flush=True)
        rows.append(dict(p=p,best_parameter=best['parameter'],candidates=choices))
    paths=[Path(__file__),HERE/'FINITE_L20_SQUARE_AVERAGE.md',Path(OLD.__file__),
           HERE/'FINITE_L20_AVERAGE_SQUARE.md',HERE/'FINITE_PAIR_SQUARE_REMAINDER.md']
    report=dict(status='PROVED_FINITE_SQUARE_AVERAGE_CHAMBER_BOUND',
        rows=OLD.rect.base.V.B.to_jsonable(rows),
        source_sha256={str(p.relative_to(ROOT)):sha256(p.read_bytes()).hexdigest()for p in paths})
    args.output.write_text(json.dumps(report,indent=2)+'\n')


if __name__=='__main__':main()
