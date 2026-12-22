#!/usr/bin/env python3
"""Exact analytic, density and prefix gates through a=0.00091."""
from fractions import Fraction as F
from pathlib import Path
from math import ceil,floor
import hashlib,json,sys
ROOT=Path(__file__).resolve().parents[2]


def prove():
    source_path=ROOT/'research/push_2026_10_24/artifacts/item12/push_best_source.json'
    source=json.loads(source_path.read_text())
    a=F('.00091');theta=F(1014587,1000000);m=8192
    beta,arc,gamma=F(1,20),F(17,100),F(255,1024)
    tau,t,sigma,delta=F(1,201),F(1,60),F(1,825),F(1,10**10)
    loss=F(source['analytic']['inherited_parameters']['large_product_loss'])
    kernel=dict(minor_actual=-F(1,120)-F(3,2)*beta+arc/2,
        minor_model=-F(1,120)-2*beta+arc,major_model=-F(1,120)-arc+1-F(7,2)*beta,
        major_actual=-F(1,120)-2*arc+F(1,2)-3*beta,arc_disjoint=1-3*arc,
        centers_inside=arc-F(3,2)*beta,center_separation=1-2*arc-F(3,2)*beta)
    transfer=dict(pointwise=gamma*beta/2-tau-72*delta-sigma,
        pair_high=gamma*t-72*delta-sigma,pair_low=beta/6-t*(F(1,2)-gamma)-72*delta-sigma,
        large_products=tau/4-loss-sigma,interval=1-2*tau-6*beta,
        specialization=beta/2-tau,pair_specialization=beta/2-t,
        truncation=beta*(1-2*tau)-beta/2,induction=sigma-a)
    fixed=dict(interval_parent=1-6*beta,parent_to_child=1-2*tau,ordered_intervals=1-t,
               product_tail=F(1,4)-2*a)
    for k,v in kernel.items():assert v==F(source['analytic']['inherited_kernel_slacks'][k])
    for k,v in transfer.items():
        if k!='induction':assert v==F(source['analytic']['inherited_transfer_slacks'][k])
    density_margin=sigma-a-(a+F(1,10000))*(theta-1)/(2-theta)
    assert min([*kernel.values(),*transfer.values(),*fixed.values(),density_margin])>0
    small=16+m*(-1+32*(a+F(1,50)));large=512+m*(-1+1024*a)
    prefix=12*(F(2)**ceil(small)+F(2)**ceil(large))
    assert prefix<F(2,10**13)
    tail_path=ROOT/'research/roadmap_2026_10_18/item12/upper_v2_local.json'
    data=json.loads(tail_path.read_text())['tail_comparison'];tail=F(0)
    for field in ('repair','deletion'):
        for degree,coefficient in data[field].items():
            s=F(degree)/2-2*a;assert s>1
            tail+=F(coefficient)*(F(2)**(-floor(512*s))+F(2)**(-floor(512*(s-1)))/(s-1))
    assert prefix+tail<F(1,10**12)
    return dict(status='PASS_EXTENDED_ANALYTIC_DENSITY_PREFIX_DOMAIN',a_max=str(a),density=str(theta),
        kernel={k:str(v)for k,v in kernel.items()},transfer={k:str(v)for k,v in transfer.items()},
        fixed={k:str(v)for k,v in fixed.items()},density_margin=str(density_margin),
        small_prefix_exponent=str(small),large_prefix_exponent=str(large),
        prefix_upper=str(prefix),tail_upper=str(tail),prefix_plus_tail_upper=str(prefix+tail),
        source_sha256={str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest()
                       for p in [Path(__file__),source_path,tail_path]})


if __name__=='__main__':
    result=prove();Path(sys.argv[1]).write_text(json.dumps(result,indent=2)+'\n');print(result['status'])
