#!/usr/bin/env python3
"""Use the whole chosen new F Gram diagonal in positive mean coupons."""
from fractions import Fraction as F
from math import prod
from pathlib import Path
import argparse
import json
import sys
sys.dont_write_bytecode=True
from restoration import I,ROOT,legacy_adapter
sys.path.insert(0,str(Path(__file__).parents[1]/'local'))
from raw_prices import raw_ledgers,up
sys.path.insert(0,str(ROOT/'research/roadmap_2026_10_18/item03'))
import direct_matching_asymmetric as direct


def chosen_sides(source,raw,rows):
    """Exact physical coefficients, enlarged within the existing price cap."""
    result=[]
    total_cap=F(0)
    for piece,record,row in zip(source['middle']['pieces'],raw['rows'],rows):
        X=int(piece['X'])
        assert X==record['X']==row['X']
        loc=piece['local'];w={k:F(v) for k,v in loc['weights'].items()}
        dm=direct.bound(X,F(loc.get('length',source['middle']['length'])),
                        tuple(map(F,loc['F']['weights'])))
        oldL=w['D']*dm['left_coefficient']-2*w['vD']
        oldR=w['D']*dm['right_coefficient']-2*w['vD']
        left=oldL+w['D']*F(record['matching']['left']['upper'])
        right=oldR+w['D']*F(record['matching']['right']['upper'])
        assert min(oldL,oldR,left,right)>=0
        cap=up((oldL+oldR)*row['i2'])+F(record['prices']['matching_increment'])
        assert (left+right)*row['i2']<=cap
        total_cap+=cap
        result.append(dict(X=X,left=left,right=right,
                           old_left=oldL,old_right=oldR,price_cap=cap))
    return result,total_cap


def coupon(system,sides,max_degree=4):
    """Empty-Q mean; all selected monomials have a single common F chart."""
    assert len(sides)==len(system.rows)
    cf=system.cf
    cl=[side['left']/row['H'] for side,row in zip(sides,system.rows)]
    cr=[side['right']/row['H'] for side,row in zip(sides,system.rows)]
    totals={}
    positive={}
    for degree in range(1,max_degree+1):
        total=I(0);count=0
        for selected in system.multisets((degree,)):
            physical=(2*prod(cf[i] for i in selected)+
                      prod(cf[i]+cl[i] for i in selected)+
                      prod(cf[i]+cr[i] for i in selected))
            choices=system.choice_weight((),selected,[F(1)]*len(cf))
            ell=system.data(selected)['ell']
            total+=physical*choices*ell
            if ell.lo>0:count+=1
        totals[degree]=total
        positive[degree]=count
    return sum(totals.values(),I(0)),totals,positive


def compute(a=F(243319543,312500000000),max_degree=4):
    source=json.loads((ROOT/'research/roadmap_2026_10_18/item12/generated_c9800_b49_source.json').read_text())
    raw=raw_ledgers(source)
    system,t=legacy_adapter(a)
    sides,cap=chosen_sides(source,raw,system.rows)
    total,by_degree,positive=coupon(system,sides,max_degree)
    from piece_restoration import compute as old_restoration
    old=old_restoration(a)
    val=lambda key:I(old[key]['lo'],old[key]['hi'])
    previous=2*val('deltaF')+2*val('deltaPair')+val('deltaK')+val('deltaKK')
    assert (total-previous).lo>0
    return dict(status='PASS_CHOSEN_NEW_F_MEAN',a=str(a),maximum_degree=max_degree,
                chosen_sides=[{k:str(v) for k,v in row.items()} for row in sides],
                price_cap_unscaled=str(cap),
                old_positive_mean=previous.record(),new_positive_mean=total.record(),
                by_degree={str(k):v.record() for k,v in by_degree.items()},
                positive_multisets=positive,
                delta_mean=(total-previous).record(),
                theta_saving=((total-previous)/64).record())


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--a',default='243319543/312500000000')
    parser.add_argument('--degree',type=int,default=4)
    args=parser.parse_args()
    result=compute(F(args.a),args.degree)
    Path(__file__).with_name(f'chosen_f_mean_degree{args.degree}.json').write_text(
        json.dumps(result,indent=2)+'\n')
    print(result['status'])
    print('theta saving',result['theta_saving'])
