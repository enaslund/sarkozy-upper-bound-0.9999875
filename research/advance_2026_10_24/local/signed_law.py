#!/usr/bin/env python3
"""Signed whole-block F comparison with bounded total variation.

All checkpoint imports are read-only.  The new family is a signed sum of
three products of positive, separately repaired prime laws; it is NOT a
product of signed prime laws.  See SIGNED_BLOCK_LAW.md.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt
from pathlib import Path
import argparse
import json
import sys

sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
FROZEN=ROOT/'research/continuation_2026_10_24/local'
sys.path.insert(0,str(FROZEN))
import raw_prices as pure
from raw_prices import I,less,serial,up,upper,log_lower_integer
from orientation_local import actual_leading
sys.path.insert(0,str(ROOT/'research/roadmap_2026_10_18/item03'))
import direct_matching_asymmetric as old_direct


@lru_cache(maxsize=1024)
def bounds(X,t=F(1,4)):
    t=F(t)
    assert X>=2**24 and 0<=t<=1
    q,r=I.of(F(1,X)),I.of(F(1,isqrt(X)))
    Z=(1-q)*(1-2*q);h=1-14*q
    e=2*q/((1-3*q)*(1-4*q))
    A=r*(1+q).sqrt()/(1-q)
    B=q/(1-q)*(1+4*q/(1-4*q)**2).sqrt()
    j=(2/(1-B)).sqrt()*(r/(1-q)+2*q/((1-q)*(1-4*q)))
    # Common actual feature frame (V0,V1,V2,W/r), before pure-pair
    # projection.  Each term is a positive monotone majorant.
    W0=q*r*(1+4*q)/((1-q)*(1-4*q))
    W12=q*r/(1-q)+2*q*q/((1-q)*(1-4*q))
    frame=1+A+2*B+W0+2*W12
    root3=I.of(3).sqrt()
    # Every positive component has raw row/column defect <=10q.
    # These exact positive estimates include the strict query collision.
    d=t-1
    row=(2-3*d)+2*(1+(2-3*d)*q)/(1-2*q)+(1-d)*(1+2*q/(1-q))
    col=(1-4*d)+2*(1+(1-4*d)*q)/(1-2*q)+(1+q)/(1-2*q)
    less(row,10);less(col,10)
    eta=10*q;hn=1-eta
    defect=(2*eta+(1+eta)*e)/(hn*(1-e))
    completion=2*defect
    query=r*(1+q).sqrt()/(1-q)
    transport=(2*e+e*e)/(1-e)**2
    constant=e*e/(1-e)**2
    # The component raw remainders: 9 nonstar coefficients at most,
    # plus the one removed query collision. Its soft constant is <=1+2q.
    component_raw=(18/Z+3)/(1-e)+(1+2*q)*constant/q
    component_norm=root3*frame+(component_raw+(transport/q)*root3*frame*r)*r
    # Normalizing each positive component separately, then repairing by
    # (R+Gamma+2M J)/(1+2M), alters its unnormalized centered operator by
    # the following coefficient times q.  Dropping 1+2M only enlarges it.
    normalizing=(eta/q)/hn*component_norm*r
    component_centered=component_norm/hn
    positive_repair=(completion/q)*(component_centered*r+2*query)
    component_change=normalizing+positive_repair
    component_remainder=(component_raw+(transport/q)*root3*frame*r+
                         component_change)
    positive_centered=root3*frame+component_remainder*r
    # The signed raw polynomial is summed BEFORE bounding its nonstars.
    # Their L1 coefficient is 9-6t; the strict-query collision is <=9q/4.
    collision=F(9,4) if t==0 or t>=F(2,X-1) else F(3)
    signed_raw=((18-12*t)/Z+collision)/(1-e)+(1+2*q)*constant/q
    new_leading=I.of(3+2*t*t).sqrt()
    signed_remainder=(signed_raw+(transport/q)*new_leading*frame*r+
                      (1+t)*component_change)
    old_remainder=((2/Z+17)/(1-e)+constant/q+
                   (14+transport/q)*frame*r)/h
    difference_remainder=old_remainder+signed_remainder
    projection=2*(1-t)*j*r
    leading=actual_leading(q,r,e,j,(t,1,1-t),False)
    symmetric=difference_remainder
    remainder=difference_remainder+projection
    old_centered=frame+old_remainder*r
    # All exact supports of size >=2; each component fixes constants.
    higher=old_centered**2+(1+t)*positive_centered**2
    less(positive_centered*r,1);less(old_centered*r,1)
    if higher.hi>symmetric.hi:symmetric=I.of(higher.hi)
    if higher.hi>remainder.hi:remainder=I.of(higher.hi)
    kappa=(4-2*t+2*t*t+2*I.of(1+t*t).sqrt()).sqrt()
    gram=kappa*frame+(old_remainder+signed_remainder)*r
    less(higher*r,gram)
    return dict(X=X,t=t,q=q,r=r,actual_frame=frame,
                component_row_over_q=row,component_column_over_q=col,
                component_marginal_defect=defect,
                component_positive_completion=completion,
                component_centered_over_r=positive_centered,
                component_change_over_q=component_change,
                signed_raw_remainder_over_q=signed_raw,
                signed_new_remainder_over_q=signed_remainder,
                old_remainder_over_q=old_remainder,
                F_symmetric_over_q=symmetric,F_leading_over_r=leading,
                F_remainder_over_q=remainder,F_arm_over_r=I.of(1),
                F_arm_weights=(F(1),t,1-t),
                F_higher_support_over_q=higher,
                matching_ideal=kappa,matching_actual=gram,
                whole_block_total_variation=1+t,
                construction='signed mixture of three positive product laws')


def matching(X,length,weights,t,bnd=None):
    assert 0<=F(length)<=F(78125,108)
    bnd=bnd or bounds(X,F(t))
    e=2*bnd['q']/((1-3*bnd['q'])*(1-4*bnd['q']))
    quotient=F(length)/log_lower_integer(X)
    count=quotient.numerator//quotient.denominator
    density=1/(1-count*e)
    less(count*e,1)
    chosen=upper(density*bnd['matching_actual'])
    old=old_direct.bound(X,F(length),tuple(map(F,weights)))
    left=up(max(F(0),chosen-old['left_coefficient']))
    right=up(max(F(0),chosen-old['right_coefficient']))
    return dict(left=I.of(left),right=I.of(right),average=I.of((left+right)/2),
                absolute_left=old['left_coefficient']+left,
                absolute_right=old['right_coefficient']+right,
                absolute_new_coefficient=chosen,density=density,count=count,
                old_left=old['left_coefficient'],old_right=old['right_coefficient'])


def raw_ledgers(source,t=F(1,4)):
    """Native-source API matching continuation raw_ledgers field names."""
    t=F(t)
    result=pure.raw_ledgers(source)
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
    result.update(status='PASS_SIGNED_WHOLE_BLOCK_LOCAL_GATES',
                  signed_parameter=str(t),orientation=None,
                  F_arm_weights=['1',str(t),str(1-t)],
                  whole_block_total_variation=str(1+t),
                  totals={k:str(v)for k,v in totals.items()},
                  scope='Local operator and matching prices. Global signed-law and envelope integration is separately required.')
    return result


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--source',type=Path)
    p.add_argument('--output',type=Path)
    p.add_argument('--t',default='1/4')
    args=p.parse_args()
    t=F(args.t)
    if args.source:
        result=raw_ledgers(json.loads(args.source.read_text()),t)
    else:
        result=dict(status='PASS_SIGNED_WHOLE_BLOCK_LOCAL_GATES',
                    rows=[bounds(X,t)for X in (2**24,25429506,39903170,2**26)])
        result=serial(result)
    if args.output:args.output.write_text(json.dumps(result,indent=2)+'\n')
    print(result['status'])
    if not args.source:
        for X in (2**24,25429506,39903170,2**26):
            b=bounds(X,t)
            print(X,{k:float(b[k].hi)for k in ('F_symmetric_over_q','F_leading_over_r','F_remainder_over_q','matching_actual')})
