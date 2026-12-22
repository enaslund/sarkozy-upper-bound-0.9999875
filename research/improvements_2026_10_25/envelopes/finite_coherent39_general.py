#!/usr/bin/env python3
"""Separate parameterized chamber law; the fixed12/5 certificate is unchanged."""
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
from hashlib import sha256
import argparse,json
import finite_coherent39_chamber as fixed

HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[2]
LOCAL=HERE.parent/'local'
SOURCE_PATHS=(Path(__file__),HERE/'FINITE_COHERENT39_GENERAL.md',
 LOCAL/'COHERENT_39_PARAMETER.md',LOCAL/'check_coherent_39_selected_matrix.py',
 LOCAL/'check_coherent_39_selected_matrix.json')+fixed.SOURCE_PATHS


EXACT_CAPS={F(67,40):F(541674864,100000000),
            F(3337,2048):F(541731064,100000000)}


@lru_cache(None)
def selected_matrix(parameter):
    report=json.loads((LOCAL/'check_coherent_39_selected_matrix.json').read_text())
    assert report['status']=='PASS_EXACT_SELECTED_COHERENT39_CHAMBER_MATRIX'
    for name,digest in report['source_sha256'].items():
        assert sha256((ROOT/name).read_bytes()).hexdigest()==digest,name
    row=report['rows'][str(parameter)]
    assert F(row['parameter'])==parameter
    assert F(row['negative_coefficient'])==EXACT_CAPS[parameter]
    return EXACT_CAPS[parameter]


@lru_cache(None)
def primitives(p):
    return fixed.bound(p)


def bound(p,parameter=F(3337,2048)):
    t=F(parameter);assert p>=2**40 and 0<=t<=F(12,5)
    inherited=primitives(p);d=inherited['ledger'];old,_=fixed.inherited();I=old.I
    q=d['q'];r=d['r'];h=d['h'];density=d['half_density'];gamma=d['frame']
    eta=F(1,100);sigma=F(13,75);mass=1+eta+t*t*sigma;l1=F(13,5)
    alpha=(2*t/mass)/F(12000,5021);assert 0<=alpha<=1
    model=(1-alpha)*I.of(30).sqrt()+alpha*F(5413,1000)
    matrix_method='convex_interval'
    if t in EXACT_CAPS:
        model=I.of(selected_matrix(t))
        matrix_method='exact_selected_rational_matrix'
    score=d['score_bound'];square=d['square_error'];linear=d['linear_error']
    D=d['old_collision'];N=d['old_nonstar'];eps=d['old_normalizer_error'];chi=d['old_variance']
    spike=d['exceptional_collision_mass'];weight=eta+(1+t*score)**2
    collision=weight*D+spike*(eta+1+2*t*l1/r+t*t*l1*l1/q)
    L=((12*r+linear)/h+score*D+l1*spike/r)/(1-eps)
    V=(square/h+(score*score+sigma)*D+(l1*l1/q+sigma)*spike)/(1-eps)
    z=mass-2*t*L-t*t*V
    error=mass*N+2*t*linear/h+t*t*square/h+collision
    centered=(mass*model*gamma*r+error)/((1-eps)*z)
    upper=(mass*I.of(30).sqrt()*gamma*r+2*t*density*r/3+error)/((1-eps)*z)
    delta=(mass*chi.sqrt()+2*t*L+t*t*V)/z
    assert z.lo>1 and upper.hi<1 and delta.hi<1
    return dict(status='PROVED_PARAMETERIZED_COHERENT39_CHAMBER',p=p,
      family='coherent_39_square',parameter=t,positive_floor=eta,
      full_negative_over_r=(centered+delta*delta)/r,
      positive_B=delta*delta/(q*(1-upper)),single_variance=delta*delta,
      range_multiplier=weight/eta,normalizer_lower=z,centered_norm=upper,marginal_l2=delta,
      ledger=dict(parameter=t,formal_mass=mass,convex_coefficient=alpha,
        leading_model_cap=model,matrix_method=matrix_method,linear_full=L,square_full=V,
        weighted_collision=collision,total_error=error),
      scope='Fixed old induced chamber half, uniform p>=endpoint; requires the same parameter in the separate layer law.')


def main():
    ap=argparse.ArgumentParser();ap.add_argument('--output',type=Path,required=True)
    ap.add_argument('--points',nargs='*',type=int,default=[2**k for k in(40,44,45,46,48)])
    ap.add_argument('--parameters',nargs='*',default=['0','1','3/2','67/40','3337/2048','2','12/5'])
    args=ap.parse_args();rows=[]
    for p in args.points:
        for t in args.parameters:
            row=bound(p,F(t));rows.append(row)
            print(p,t,float(row['full_negative_over_r'].hi),flush=True)
    old,_=fixed.inherited()
    out=dict(status='PROVED_PARAMETERIZED_COHERENT39_CHAMBER',
      rows=old.rect.base.V.B.to_jsonable(rows),
      source_sha256={str(p.relative_to(ROOT)):sha256(p.read_bytes()).hexdigest()for p in SOURCE_PATHS})
    args.output.write_text(json.dumps(out,indent=2)+'\n')


if __name__=='__main__':main()
