#!/usr/bin/env python3
"""Same-law negative chamber refinement using exact single-pin score bounds."""
from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
import argparse,json
import finite_coherent39_general as general

HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[2]
SOURCE_PATHS=(Path(__file__),HERE/'COHERENT39_SINGLE_PIN_REFINEMENT.md',
 HERE/'check_coherent39_single_pins.py',HERE/'check_coherent39_accounting.py',
 HERE/'check_coherent_rectangle_covariance.py',
 ROOT/'research/advance_2026_10_24/local/L20_COLLISION_BALANCED.md')+general.SOURCE_PATHS


def bound(p,parameter=F(3337,2048)):
    t=F(parameter);assert p>=2**40 and 0<=t<=F(12,5)
    result=general.bound(p,t);d=general.primitives(p)['ledger']
    q=d['q'];r=d['r'];eta=F(1,100);ell=F(13,5)
    e2=r+48*q;e3=5*r+96*q;e4=17*r+192*q
    lower=(1-r-24*q)**4*(1-6*q)**2
    core=32*q*(1+e3)**2*(1+e4)**3/lower
    pair=32*q*(1+e2)*(1+e3)**2*(1+e4)**2/lower
    multiple=(1+e4)**6*sum(c*q**k for k,c in
      enumerate((0,96,3712,81920,1245184,12582912,67108864))if k>=2)/lower
    bc=F(64,5)+F(8,5)*r;bs=10+F(11,5)*r;bx=F(26,3)+F(31,15)*r
    def weight(x):return eta+(1+t*x)**2
    collision=core*weight(bc)+pair*(weight(bs)+weight(bx))+multiple*weight(14+r)
    collision+=d['exceptional_collision_mass']*(eta+1+2*t*ell/r+t*t*ell*ell/q)
    ledger=result['ledger'];mass=ledger['formal_mass'];model=ledger['leading_model_cap']
    error=mass*d['old_nonstar']+2*t*d['linear_error']/d['h']+t*t*d['square_error']/d['h']+collision
    centered=(mass*model*d['frame']*r+error)/((1-d['old_normalizer_error'])*result['normalizer_lower'])
    negative=(centered+result['marginal_l2']**2)/r
    if t:
        assert collision.hi<ledger['weighted_collision'].lo
        assert negative.hi<result['full_negative_over_r'].lo
    old_negative=result['full_negative_over_r']
    result.update(status='PROVED_COHERENT39_SINGLE_PIN_CHAMBER_REFINEMENT',
      full_negative_over_r=negative,
      ledger=dict(ledger,weighted_collision=collision,total_error=error,
        previous_negative=old_negative,negative_gain=old_negative-negative,
        core_single_mass=core,one_private_type_mass=pair,multiple_mass=multiple,
        core_score=bc,same_layer_private_score=bs,cross_layer_private_score=bx),
      scope='Same coherent39 law and parameter. Only full_negative_over_r is sharpened; all positive, marginal, range, normalizer and layer fields retain the general certificate.')
    return result


def main():
    ap=argparse.ArgumentParser();ap.add_argument('--output',type=Path,required=True)
    ap.add_argument('--points',nargs='*',type=int,default=[2**k for k in(40,44,45,46,48)])
    ap.add_argument('--parameters',nargs='*',default=['0','1','3/2','67/40','3337/2048','2','12/5'])
    args=ap.parse_args();rows=[]
    for p in args.points:
        for parameter in args.parameters:
            row=bound(p,F(parameter));rows.append(row)
            print(p,parameter,float(row['full_negative_over_r'].hi),
                  float(row['ledger']['negative_gain'].lo),flush=True)
    old,_=general.fixed.inherited()
    out=dict(status='PROVED_COHERENT39_SINGLE_PIN_CHAMBER_REFINEMENT',
      rows=old.rect.base.V.B.to_jsonable(rows),
      source_sha256={str(p.relative_to(ROOT)):sha256(p.read_bytes()).hexdigest()for p in SOURCE_PATHS})
    args.output.write_text(json.dumps(out,indent=2)+'\n')


if __name__=='__main__':main()
