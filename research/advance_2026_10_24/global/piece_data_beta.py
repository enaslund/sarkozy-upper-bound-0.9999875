#!/usr/bin/env python3
"""Fresh restoration and start sums for the rebalanced Gram reference.

Unlike the old full closing driver, this computes only inputs needed by
the continuation. Source local coefficients remain independently checked
premises. Every retained scalar is an outward rational bound.
"""
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt
from pathlib import Path
import csv
import hashlib
import json
import sys

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
OLD=ROOT/'research/roadmap_2026_10_18'
sys.path.insert(0,str(ROOT/'research/push_2026_10_24/tools'))
from prime_envelope import I,exp
sys.path.insert(0,str(OLD/'item03'))
import independent_closing as legacy
import direct_matching_asymmetric as direct

GRID=10**30


def up(x):
    x=F(x)
    return F(-((-x.numerator*GRID)//x.denominator),GRID)


def hi(x):
    return up(x['hi'])


@lru_cache(maxsize=8)
def finite_starts(budget_id,histogram_path=None):
    values=defaultdict(F)
    counts=defaultdict(int)
    histogram_path=Path(histogram_path or OLD/'item06/exact_block_histogram.csv')
    with histogram_path.open() as stream:
        for row in csv.DictReader(stream):
            if int(row['budget_id'])!=budget_id:
                continue
            j,n,w=int(row['part_id']),int(row['blocks']),int(row['w2_2pow95'])
            assert w>=n
            values[j]+=F(w-n,2**95)
            counts[j]+=n
    return values,counts


def analytic_starts(X,Y,spec):
    """Global theta partial summation, including every cardinality jump."""
    stop=4800162890
    if Y<=stop:
        return I(0)
    left=max(X,stop)
    lx,ly=I(left).ln(),I(Y).ln()
    m=spec['cells']
    counts=[None]*m
    for run in spec['runs']:
        for j in range(run['first_cell'],run['last_cell']+1):
            assert counts[j] is None
            counts[j]=run['prime_count']
    assert all(isinstance(n,int) and n>0 for n in counts)
    eps=I(F(2411,5000000))/lx
    integral=jumps=I(0)
    previous=None
    for j,n in enumerate(counts):
        v0=(1-F(j,m))*lx+F(j,m)*ly
        v1=(1-F(j+1,m))*lx+F(j+1,m)*ly
        g=F(1,n)
        integral+=g*(v1/v0).ln()
        if previous is not None:
            jumps+=max(F(0),g-previous)/v0
        previous=g
    boundary=F(1,counts[0])/lx
    result=(F(1,2)-eps)*integral-2*eps*(boundary+jumps)
    return I(max(0,result.lo),max(0,result.hi))


def compute(source,evidence,variant='weighted'):
    assert variant in ('weighted','modular')
    beta=F(source['advance_reference_bracket']['beta']);assert 1<=beta<=2
    meta=source['exact_log_budget_middle']
    portfolio=next(r for r in evidence['portfolios'] if r['budget_id']==meta['budget_id'])
    budget=F(meta['actual_partition_budget'])
    local_length=F(source['middle']['length'])
    assert budget<=local_length
    histogram_path=ROOT/meta.get('histogram','research/roadmap_2026_10_18/item06/exact_block_histogram.csv')
    finite,counts=finite_starts(meta['budget_id'],str(histogram_path))
    rows=[]
    matching=F(0)
    for piece,band in zip(source['middle']['pieces'],portfolio['bands']):
        X,Y=int(piece['X']),int(piece['Y'])
        assert (X,Y)==(band['X'],band['Y'])
        loc=piece['local']
        w={k:F(v)for k,v in loc['weights'].items()}
        q,r=F(1,X),F(1,isqrt(X))
        # Every block's true log product is <=budget. This improves the
        # count in the restoration independently of the retained local cap.
        n=(budget/legacy.log_lower_integer(X)).__floor__()
        M,chi=legacy.root_data(X,n,variant)
        h=(3*w['D']+2*w['S']+w['vL'])*r
        h+=(6*w['R']+3*w['vD']+2*w['vS'])*r*r
        h+=(2*w['C']+6*w['vR'])*r**3+2*w['vC']*r**4
        Z=(1-q)*(1-2*q)
        rho=r*(1+q)/(1-q)
        gamma=1+rho+q*(1+rho)/(1-2*q)
        eta=2*q*(1-q)/((1-3*q)*(1-4*q))
        den=1-(2/Z+36)*q
        kf=((gamma*r+(2/Z+36)*q)/den+eta**2)/(1-eta)
        ke=F(3,X-3)
        eps=(hi(loc['rows']['2']['f'])+hi(loc['rows']['2']['h']))*r
        H=(1+F(2,X-4))**n
        finite_sum=F(0)
        for part in band['finite_parts']:
            assert counts[part['part_id']]==part['blocks']
            finite_sum+=finite[part['part_id']]
        spec=next((v for v in band['analytic']if v['degree']==2),None)
        analytical=analytic_starts(X,Y,spec)
        starts=finite_sum+F(analytical.lo)
        dm=direct.bound(X,local_length,tuple(map(F,loc['F']['weights'])))
        kL=w['D']*dm['left_coefficient']-beta*w['vD']
        kR=w['D']*dm['right_coefficient']-beta*w['vD']
        assert min(kL,kR)>=0 and 0<=kf<1 and 0<=ke<1
        i2,i3,i4=map(hi,piece['degree_charges'])
        matching+=up((kL+kR)*i2)
        rows.append(dict(X=X,h=str(up(h)),M=str(M),chi=str(chi),H=str(up(H)),
            vD=str(w['vD']),kf=str(up(kf)),ke=str(up(ke)),eps=str(up(eps)),
            starts=str(starts),i2=str(i2),extra_ratio=str((kL+kR)/(beta*w['vD'])),
            f=str(2*up(w['D']*hi(loc['F']['skew_coefficient'])*i2)),
            e=str(2*up(w['S']*hi(loc['E']['skew_coefficient'])*i2)),
            sf=str(up(2*w['D']*hi(loc['F']['symmetric_coefficient'])*i2)),
            se=str(up(2*w['S']*hi(loc['E']['symmetric_coefficient'])*i2)),
            count=n))
    a=F(source['a'])
    return dict(status='PASS_BETA_NATIVE_PIECE_INPUTS',beta=str(beta),a=str(a),Q=source['middle']['Q'],
        budget_id=meta['budget_id'],actual_budget=str(budget),local_cap=str(local_length),
        root_variant=variant,selected_cap=exp(2*a*budget).record(),
        old_direct_matching_price=str(matching),rows=rows,
        source_sha256={str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest()
            for p in (Path(__file__),Path(legacy.__file__),Path(direct.__file__),
                      histogram_path)})


if __name__=='__main__':
    import argparse
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--source',type=Path,required=True)
    ap.add_argument('--evidence',type=Path,required=True)
    ap.add_argument('--variant',choices=('weighted','modular'),default='weighted')
    ap.add_argument('--output',type=Path,required=True)
    args=ap.parse_args()
    result=compute(json.loads(args.source.read_text()),json.loads(args.evidence.read_text()),args.variant)
    args.output.write_text(json.dumps(result,indent=2)+'\n')
    print(result['status'],result['Q'],result['actual_budget'],len(result['rows']))
