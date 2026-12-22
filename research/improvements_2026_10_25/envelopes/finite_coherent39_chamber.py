#!/usr/bin/env python3
"""Finite fixed-reference chamber ledger for the 39-trace positive law."""
from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
import argparse, json
from finite_pair_gap_chamber import inherited

HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[2]
SOURCE_PATHS=(Path(__file__),HERE/'FINITE_COHERENT39_CHAMBER.md',
 HERE/'check_coherent39_accounting.py',
 ROOT/'research/improvements_2026_10_25/local/COHERENT_39_ALL_CUTS.md',
 ROOT/'research/improvements_2026_10_25/local/check_coherent_39_all_cuts.py',
 ROOT/'research/improvements_2026_10_25/local/check_coherent_39_all_cuts.json',
 ROOT/'research/further_2026_10_25/envelopes/finite_l20_average_square.py',
 ROOT/'research/advance_2026_10_24/local/l20_collision_balanced.py',
 ROOT/'research/advance_2026_10_24/local/L20_FULL_STAR.md')


def bound(p):
    assert p>=2**40
    old,_=inherited();I=old.I
    prior=old.bound(p,F(1));d=prior['inputs'];base=old.old.certify(p)
    q=F(1,p);r=d['r'];theta=(1-q)*(1-3*q)*(1-7*q)
    h=(1-4*q)*(1-5*q);density=16/(theta*h)
    eta=F(1,100);t=F(12,5);sigma=F(13,75);mass=1+eta+t*t*sigma
    assert mass==F(5021,2500)
    assert (d['N']/q).hi<282 and(d['a_minus_one_l2']/r).hi<F(9,2)
    assert d['a_upper'].hi<F(1001,1000) and d['a_norm'].hi<F(1001,1000)
    assert d['frame'].hi<F(1002001,1000000)
    a=d['a_upper'];a2=d['a_norm'];D=base['collision'];eps=base['epsZ']
    da=d['a_minus_one_l2'];other=base['rectangular']['other_singular_upper']
    assert ((2*da+da*da+a2*other+other*other)/(h*r)).hi<15
    chi=base['constant_coupling_squared'];N=base['retained_nonstar']
    gamma=1+434*r;score=14+r;l1=F(13,5)
    square=q*(256*a*(F(20992,225)/theta+F(2108,225)/(1-q))
                +(F(32,225)+F(8,25)+F(2028,25))*a2*a2)
    assert (square/q).hi<26400
    linear=12500*q
    spike=144*65536*density*q**3
    weight=eta+(1+t*score)**2
    weighted_collision=weight*D+spike*(eta+1+2*t*l1/r+t*t*l1*l1/q)
    linear_full=((12*r+linear)/h+score*D+l1*spike/r)/(1-eps)
    square_full=(square/h+(score*score+sigma)*D+(l1*l1/q+sigma)*spike)/(1-eps)
    z=mass-2*t*linear_full-t*t*square_full
    assert z.lo>1
    error=mass*N+2*t*linear/h+t*t*square/h+weighted_collision
    leading=mass*F(5413,1000)*gamma*r
    # The independent core/mixed mean-frame gate is far below this branch.
    private_gram=1+q/(1-q)+2*q*r/(1-q)
    mixed_mean=private_gram*(1+45*r+60*q)/h
    invariant=2*t*r*(F(7,100)*16/(theta*h)+F(21,100)*mixed_mean)
    assert invariant.hi<leading.lo
    centered=(leading+error)/((1-eps)*z)
    centered_upper=(mass*I.of(30).sqrt()*gamma*r+2*t*density*r/3+error)/((1-eps)*z)
    delta=(mass*chi.sqrt()+2*t*linear_full+t*t*square_full)/z
    assert delta.hi<1 and centered_upper.hi<1
    negative=(centered+delta*delta)/r
    positive=delta*delta/(q*(1-centered_upper))
    return dict(status='PROVED_FINITE_COHERENT39_CHAMBER',p=p,
      parameter=t,positive_floor=eta,family='coherent39_square',
      full_negative_over_r=negative,positive_B=positive,
      single_variance=delta*delta,range_multiplier=weight/eta,
      normalizer_lower=z,centered_norm=centered_upper,marginal_l2=delta,
      ledger=dict(q=q,r=r,theta=theta,h=h,half_density=density,formal_mass=mass,
       score_bound=score,frame=gamma,linear_error=linear,square_error=square,
       exceptional_collision_mass=spike,weighted_collision=weighted_collision,
       full_linear_norm=linear_full,full_square_error=square_full,
       old_nonstar=N,old_collision=D,old_normalizer_error=eps,old_variance=chi,
       leading_negative=leading,invariant_negative=invariant,error=error),
      scope='Same fixed uniform induced half as native completion; no inverse new-marginal factor. Separate layer/native/scalar certificates are required.')


def main():
    ap=argparse.ArgumentParser();ap.add_argument('--output',type=Path,required=True)
    ap.add_argument('--points',nargs='*',type=int,default=[2**k for k in range(40,49)])
    args=ap.parse_args();rows=[]
    for p in args.points:
        row=bound(p);rows.append(row)
        print(p,float(row['full_negative_over_r'].hi),float(row['positive_B'].hi),flush=True)
    old,_=inherited()
    out=dict(status='PROVED_FINITE_COHERENT39_CHAMBER',rows=old.rect.base.V.B.to_jsonable(rows),
      source_sha256={str(p.relative_to(ROOT)):sha256(p.read_bytes()).hexdigest() for p in SOURCE_PATHS if p.exists()})
    args.output.write_text(json.dumps(out,indent=2)+'\n')


if __name__=='__main__':main()
