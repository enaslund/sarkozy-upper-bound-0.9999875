#!/usr/bin/env python3
"""Full author scalar with the reviewed accepting middle-C2 replacement.

Reference, Gram bracket, F/E envelopes and restoration are unchanged.
The new generic symmetric/skew prices replace exactly2wC I3 perpiece.
Independent price/scalar verification is still required for promotion.
"""
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
from math import isqrt
import argparse
import json
import sys
import time

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
sys.dont_write_bytecode=True
sys.path.insert(0,str(ROOT/'research/improvements_2026_10_25/global'))
import reclose as R


def apply_prices(case,source):
    changes=[]
    total_s=F(0);total_a=F(0)
    for piece,row in zip(source['middle']['pieces'],case.raw_rows):
        x=int(piece['X']);w=F(piece['local']['weights']['C'])
        _,i3,i4=(F(z['hi']) for z in piece['degree_charges'])
        deleted=2*w*i3
        new_s=2*w*i3/F(x)/(1-F(1,x))**2
        new_a=2*w*i4/(1-F(1,x))
        assert row['other_s']>=deleted>new_s>=0
        row['other_s']+=new_s-deleted
        row['other_a']+=new_a
        total_s+=new_s-deleted;total_a+=new_a
        changes.append(dict(X=x,old_symmetric_deletion=str(deleted),
                            new_symmetric=str(new_s),new_skew=str(new_a)))
    case.totals['other_s']+=total_s
    case.totals['S_middle']+=total_s
    case.totals['other_a']+=total_a
    case.totals['A_middle']+=total_a
    assert case.totals['other_s']==sum(row['other_s'] for row in case.raw_rows)
    assert case.totals['other_a']==sum(row['other_a'] for row in case.raw_rows)
    return dict(anchor=str(case.a0),delta_S=str(total_s),delta_A=str(total_a),pieces=changes,
                prescription='Remove2wC I3; add2wC I3/[X(1-1/X)^2] toS and2wC I4/(1-1/X) toA. Same generic changes enterT; B,N,reference andF/E discounts unchanged.')


def apply_merge_prices(case,source):
    changes=[];ds=F(0);da=F(0)
    for piece,row in zip(source['middle']['pieces'],case.raw_rows):
        x=int(piece['X']);q=F(1,x);r=F(1,isqrt(x))
        w=F(piece['local']['weights']['R'])
        g=sum(F(z['coefficient']['hi']) for z in piece['local']['G'])
        _,i3,i4=(F(z['hi']) for z in piece['degree_charges'])
        old=w*g*i3
        gs=20/((1-2*q)*(1-3*q))+4/(1-2*q)+2/(1-q)
        ga=4*(1+8*r)/((1-2*q)*(1-3*q))+2/(1-q)
        new_s=w*gs*i4;new_a=w*ga*i3
        assert row['other_s']>=old>new_s>=0
        assert row['other_a']>=old>new_a>=0
        row['other_s']+=new_s-old;row['other_a']+=new_a-old
        ds+=new_s-old;da+=new_a-old
        changes.append(dict(X=x,old_symmetric_and_skew=str(old),
                            new_symmetric=str(new_s),new_skew=str(new_a),
                            gS=str(gs),gA=str(ga)))
    for key in ('other_s','S_middle'):case.totals[key]+=ds
    for key in ('other_a','A_middle'):case.totals[key]+=da
    assert case.totals['other_s']==sum(row['other_s'] for row in case.raw_rows)
    assert case.totals['other_a']==sum(row['other_a'] for row in case.raw_rows)
    return dict(delta_S=str(ds),delta_A=str(da),pieces=changes,
                prescription='Replace wR gSigma I3 in both OTHER S/A by wR gS I4 and wR gA I3. Same generic changes enterT; all reference/F/E inputs unchanged.')


def apply_norm_normalization(case,source):
    changes=[];scale=10**60
    chosen_E_reserve=F(0)
    deltas={k:F(0) for k in case.totals}
    for piece,row in zip(source['middle']['pieces'],case.raw_rows):
        y=int(piece['Y']);w={k:F(v) for k,v in piece['local']['weights'].items()}
        r=F(isqrt(scale*scale//y),scale)
        assert y*r*r<=1
        z=(1+(3*w['D']+2*w['S']+w['vL'])*r
           +(6*w['R']+3*w['vD']+2*w['vS'])*r*r
           +(2*w['C']+6*w['vR'])*r**3+2*w['vC']*r**4)
        exact=1/z;grid=10**30
        factor=F(-((-exact.numerator*grid)//exact.denominator),grid)
        assert 1/z<=factor<1
        before=dict(row)
        for k in row:
            if k!='matching_increment':
                row[k]*=factor
                if k in deltas:deltas[k]+=row[k]-before[k]
        chosen_E_reserve+=(before['SE']+before['GE'])-(row['SE']+row['GE'])
        changes.append(dict(X=int(piece['X']),Y=y,radial_lower=str(r),
                            normalizer_lower=str(z),factor=str(factor)))
    for k,v in deltas.items():case.totals[k]+=v
    # Composite totals are not stored as per-piece row entries.
    case.totals['S_middle']=sum(row['SF']+row['SE']+row['other_s'] for row in case.raw_rows)
    case.totals['A_middle']=sum(row['GF']+row['GE']+row['other_a'] for row in case.raw_rows)
    return dict(pieces=changes,chosen_E_price_reserve=str(chosen_E_reserve),prescription='Retain the physical laws and all first-stage/restoration primitives. Divide assigned CP4 per-piece norm and arm prices by a rational lower bound for Z(Y). Leave matching_increment and old_direct_matching_price unchanged, a conservative CP6 choice.')


def apply_first_normalization(case,source,normalization):
    factors=[F(v['factor']) for v in normalization['pieces']]
    result={}
    for key in ('U0','positive','sharp','variation'):
        old=case.mid[key]
        assigned=[F(p['charges'][key].get('exact_hi',p['charges'][key]['hi']))
                  for p in source['middle']['pieces']]
        slack=old-sum(assigned)
        assert slack>=0
        new=slack+sum(c*v for c,v in zip(factors,assigned))
        assert 0<new<=old
        case.mid[key]=new
        result[key]=dict(old=str(old),new=str(new),retained_rounding_slack=str(slack))
    old_bg=case.invariant_background_price
    bg=sum(c*F(v['invariant']) for c,v in zip(factors,case.further_background['rows']))
    assert 0<bg<=case.mid['U0']
    case.invariant_background_price=bg
    result['invariant_background']=dict(old=str(old_bg),new=str(bg))
    old_sym=F(case.invariant_error_price['symmetric_per_tag'])
    new_sym=sum(c*F(v['price']) for c,v in zip(factors,case.invariant_error_price['rows']))
    sharp=case.mid['sharp']/2
    assert 0<=new_sym<=sharp
    scaled_sym_rows=[dict(v,price=str(c*F(v['price'])),
                          original_price=v['price'],normalization_factor=str(c))
                     for c,v in zip(factors,case.invariant_error_price['rows'])]
    case.invariant_error_price=dict(case.invariant_error_price,rows=scaled_sym_rows,
        symmetric_per_tag=str(new_sym),sharp_per_tag=str(sharp),
        one_delta_price_saving=str(sharp-new_sym))
    result['symmetric_per_tag']=dict(old=str(old_sym),new=str(new_sym),
                                    one_delta_price_saving=str(sharp-new_sym))
    assert case.mid['sharp']<=case.mid['variation']
    return result


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--a',default='177906287/200000000000')
    parser.add_argument('--design',type=Path,required=True)
    parser.add_argument('--density',default='1')
    parser.add_argument('--K',type=int,default=890666)
    parser.add_argument('--merge-repair',action='store_true')
    parser.add_argument('--norm-normalization',action='store_true')
    parser.add_argument('--first-normalization',action='store_true')
    parser.add_argument('--upper-normalization',action='store_true')
    parser.add_argument('--output',type=Path,default=HERE/'constant_repair_scalar.json')
    args=parser.parse_args();started=time.monotonic()
    read=lambda p:json.loads(p.read_text())
    design_path=args.design.resolve();base=design_path.parent;design=read(design_path)
    paths={k:(base/v).resolve() for k,v in design['inputs'].items()}
    source=read(paths['source'])
    case=R.BASE.make(source,read(paths['evidence']),paths['upper'],
                     read(paths['envelopes']),F(design['law_parameter']))
    prices=apply_prices(case,source)
    merge_prices=apply_merge_prices(case,source) if args.merge_repair else None
    normalized=apply_norm_normalization(case,source) if args.norm_normalization else None
    assert not args.first_normalization or normalized
    first_normalized=apply_first_normalization(case,source,normalized) if args.first_normalization else None
    upper_normalized=None
    if args.upper_normalization:
        import upper_normalization
        upper_normalized=upper_normalization.install(case,R.I)
    a=F(args.a)
    assert F(design['a'])<=a<=F(9,10000)
    density=F(args.density)
    assert 1<=density<=F(1014587,1000000)
    if density>1:
        from density_restoration_diagnostic import new_restore
        import restoration,piece_cap_restoration
        saved_restore=restoration.restore
        restoration.restore=new_restore;piece_cap_restoration.restore=new_restore
    try:
        value=case.evaluate(a,args.K,restoration_anchor=a)
    finally:
        if density>1:
            restoration.restore=saved_restore;piece_cap_restoration.restore=saved_restore
    if normalized:
        I=R.I;iv=lambda v:I(v['lo'],v['hi'])
        reserve=F(normalized['chosen_E_price_reserve'])*(2*(a-case.a0)*I(case.budget)).exp()
        old_error=iv(value['components']['mean_error'])
        new_error=old_error*reserve.exp()
        delta=new_error-old_error
        value['ledger']['T']=(iv(value['ledger']['T'])+reserve).record()
        value['ledger']['M']=(iv(value['ledger']['M'])-delta).record()
        value['components']['mean_error']=new_error.record()
        value['theta']=(iv(value['theta'])+delta/64).record()
        normalized['repriced_chosen_E_reserve']=reserve.record()
    value=R.replace_index(value)
    if density>1:
        I=R.I;iv=lambda v:I(v['lo'],v['hi'])
        B,S,A,RI=(iv(value['ledger'][k]) for k in ('B','S','A','RI'))
        newW=B*(S+A).exp()*((1+RI/2*(-(1-density/36)*I(args.K).ln()).exp())**6-1)
        value['theta']=(iv(value['theta'])-iv(value['components']['W'])+newW).record()
        value['components']['W']=newW.record()
    value['epsilon']=str(a/(72-density));value['density_exponent']=str(density)
    result=dict(status='AUTHOR_CONSTANT_REPAIR_SCALAR_PENDING_INDEPENDENT_CHECK',
                a=str(a),epsilon=str(a/(72-density)),density_exponent=str(density),K=args.K,closes=F(value['theta']['hi'])<1,
                full=value,new_prices=prices,new_merge_prices=merge_prices,norm_normalization=normalized,first_normalization=first_normalized,upper_normalization=upper_normalized,
                scope='Reviewed C2 accepting-law replacement and complete author formulas. Independent arithmetic and proof integration are still required; selected theorem unchanged.',
                source_sha256={str(p.relative_to(ROOT)):sha256(p.read_bytes()).hexdigest()
                               for p in (Path(__file__),design_path,*paths.values())},
                seconds=time.monotonic()-started)
    args.output.write_text(json.dumps(result,indent=2)+'\n')
    print(result['status'], 'a=',a,'epsilon=',a/(72-density),'Theta=',value['theta']['hi'],flush=True)


if __name__=='__main__':main()
