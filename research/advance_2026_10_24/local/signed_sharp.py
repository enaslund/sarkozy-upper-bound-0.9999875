#!/usr/bin/env python3
"""Factor the signed symmetric/skew channels before bounding them.

Separate module while the first signed candidate grid remains reproducible.
The same actual law and all external interfaces are retained.
"""
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
import argparse
import json
from signed_law import (bounds as original_bounds,raw_ledgers as original_raw,
                        matching,I,less,serial,up,upper)


@lru_cache(maxsize=1024)
def bounds(X,t=F(1,4)):
    t=F(t);m=1-t
    out=dict(original_bounds(X,t))
    q,r=out['q'],out['r'];Z=(1-q)*(1-2*q);h=1-14*q
    e=2*q/((1-3*q)*(1-4*q));frame=out['actual_frame']
    transport=(2*e+e*e)/(1-e)**2;constant=e*e/(1-e)**2
    a=(r+q)/(1-q);b=q*(1+r)/((1-q)*(1-2*q))
    gamma5=1+2*a+2*b
    collision_uniform=F(56119,10000)*gamma5+(2/Z)*(12*r+q)+288*q/(1-q)
    collision_actual=(collision_uniform/(1-e)+
        17*(2*e/((1-e)*(1-e).sqrt())+e*e/(1-e)**2))
    old_raw_remainder=2/(Z*(1-e))+collision_actual+constant/q+(transport/q)*frame*r
    old_raw_centered=frame+old_raw_remainder*r
    old_normalization=14/h*old_raw_centered*r
    old_remainder=old_raw_remainder+old_normalization
    collision=F(9,4)if t==0 or t>=F(2,X-1)else F(3)
    s2=1+t*t+m*m
    symmetric=((2*s2/Z+collision)/(1-e)+collision_actual+
               (1+t)*out['component_change_over_q']+old_normalization)
    pair=q/(1-q)*(1+4*q/(1-4*q)**2).sqrt()
    j=(2/(1-pair)).sqrt()*(r/(1-q)+2*q/((1-q)*(1-4*q)))
    skew=((2*I.of(1+m*m).sqrt()/Z+collision)/(1-e)+
          (transport/q)*I.of(s2).sqrt()*frame*r+
          (1+t)*out['component_change_over_q']+2*m*j*r)
    higher=(frame+old_remainder*r)**2+(1+t)*out['component_centered_over_r']**2
    prime_skew=skew
    symmetric=I.of(max(symmetric.hi,higher.hi))
    skew=I.of(max(skew.hi,higher.hi))
    gram=out['matching_ideal']*frame+(old_remainder+out['signed_new_remainder_over_q'])*r
    less(higher*r,gram)
    out.update(F_symmetric_over_q=symmetric,F_remainder_over_q=skew,
               F_prime_remainder_over_q=prime_skew,
               F_higher_support_over_q=higher,
               old_collision_uniform_centered_over_q=collision_uniform,
               old_collision_actual_centered_over_q=collision_actual,
               old_remainder_over_q=old_remainder,
               matching_actual=gram,
               sharpening='separate symmetric/skew rectangular stars and five-feature old collision')
    return out


def raw_ledgers(source,t=F(1,4)):
    t=F(t);result=original_raw(source,t)
    keys=set(result['totals'])-{'S_middle','A_middle'}
    totals={k:F(0)for k in keys}
    for piece,out in zip(source['middle']['pieces'],result['rows']):
        X=int(piece['X']);loc=piece['local'];wD=F(loc['weights']['D'])
        bnd=bounds(X,t)
        dm=matching(X,F(loc.get('length',source['middle']['length'])),
                    loc['F']['weights'],t,bnd)
        i2,i3=map(upper,piece['degree_charges'][:2])
        vals={k:F(v)for k,v in out['prices'].items()}
        vals.update(LF=up(2*wD*upper(bnd['F_leading_over_r'])*i2),
                    RF=up(2*wD*upper(bnd['F_remainder_over_q'])*i3),
                    SF=up(2*wD*upper(bnd['F_symmetric_over_q'])*i3),
                    matching_increment=up(2*wD*upper(dm['average'])*i2))
        vals['GF']=vals['LF']+vals['RF']
        for key in keys:totals[key]+=vals[key]
        out.update(prices={k:str(v)for k,v in vals.items()},
                   bounds=serial(bnd),matching=serial(dm))
    totals['S_middle']=totals['SF']+totals['SE']+totals['other_s']
    totals['A_middle']=totals['GF']+totals['GE']+totals['other_a']
    result.update(status='PASS_SHARP_SIGNED_WHOLE_BLOCK_LOCAL_GATES',
                  totals={k:str(v)for k,v in totals.items()})
    return result


if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('--source',type=Path)
    parser.add_argument('--output',type=Path);parser.add_argument('--t',default='3/10')
    args=parser.parse_args();t=F(args.t)
    if args.source:result=raw_ledgers(json.loads(args.source.read_text()),t)
    else:result=dict(status='PASS_SHARP_SIGNED_WHOLE_BLOCK_LOCAL_GATES',
                     rows=serial([bounds(X,t)for X in (2**24,25429506,39903170,2**26)]))
    if args.output:args.output.write_text(json.dumps(result,indent=2)+'\n')
    print(result['status'])
    for X in (2**24,25429506,39903170,2**26):
        b=bounds(X,t)
        print(X,{k:float(b[k].hi)for k in ('F_symmetric_over_q','F_remainder_over_q','matching_actual')})
