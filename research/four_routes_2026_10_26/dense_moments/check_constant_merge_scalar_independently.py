#!/usr/bin/env python3
"""Independent full scalar with accepting C2 and six actual G repairs.

Retains the immutable C2 replay as a provider of the historical independent
assembly. Rebuilds all generic polynomial coefficients before invoking it.
No normalization discount is included by this checker.
"""
from fractions import Fraction as F
from hashlib import sha256
from math import isqrt
from pathlib import Path
import argparse
import importlib.util
import json
import sys

sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
spec=importlib.util.spec_from_file_location('independent_constant_repair_base',
    HERE/'check_constant_repair_scalar_independently.py')
BASE=importlib.util.module_from_spec(spec)
sys.modules[spec.name]=BASE
spec.loader.exec_module(BASE)
original_prices=BASE.primitive_prices


def rebuilt_prices(piece):
    out=original_prices(piece)
    x=int(piece['X']); loc=piece['local']; root=isqrt(x)
    w=F(loc['weights']['R']); c=F(loc['weights']['C'])
    i3,i4=(F(z['hi']) for z in piece['degree_charges'][1:])
    s3,s4,a3=(F(loc[k]['hi']) for k in ('S3','S4','A3'))
    old_coefficient=w*sum((F(g['coefficient']['hi']) for g in loc['G']),F(0))
    gs=F(20*x*x,(x-2)*(x-3))+F(4*x,x-2)+F(2*x,x-1)
    ga=F(4*x*x*(root+8),root*(x-2)*(x-3))+F(2*x,x-1)
    assert root*root<=x<(root+1)**2
    assert s3-2*c-old_coefficient>=0 and a3-old_coefficient>=0
    old=old_coefficient*i3
    new_s=w*gs*i4; new_a=w*ga*i3
    assert old>new_s>=0 and old>new_a>=0
    # Direct polynomial reconstruction; preserve the original rounding slack.
    out['new_s']=(s3-2*c-old_coefficient)*i3+(s4+w*gs)*i4+out['new_C_s']+out['symmetric_rounding_slack']
    out['new_a']=(a3-old_coefficient+w*ga)*i3+out['new_C_a']+out['skew_rounding_slack']
    out.update(old_G_s_and_a=old,new_G_s=new_s,new_G_a=new_a,gS=gs,gA=ga)
    return out


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--a',default='44449/50000000')
    p.add_argument('--K',type=int,default=890666)
    p.add_argument('--author',type=Path,default=ROOT/'research/four_routes_2026_10_26/coordinator_review/constant_merge_repair_scalar.json')
    p.add_argument('--output',type=Path,default=HERE/'independent_constant_merge_scalar.json')
    args=p.parse_args()
    BASE.primitive_prices=rebuilt_prices
    sys.argv=[str(BASE.__file__),'--a',args.a,'--K',str(args.K),'--author',str(args.author),'--output',str(args.output)]
    BASE.main()
    result=json.loads(args.output.read_text()); author=json.loads(args.author.read_text())
    assert author.get('norm_normalization') is None, 'Normalization requires a separate proof and adapter.'
    other={row['X']:row for row in author['new_merge_prices']['pieces']}
    assert len(other)==len(result['independent_C2_prices'])==33
    for row in result['independent_C2_prices']:
        target=other[row['X']]
        for independent,field in [('old_G_s_and_a','old_symmetric_and_skew'),
                ('new_G_s','new_symmetric'),('new_G_a','new_skew'),('gS','gS'),('gA','gA')]:
            assert F(row[independent])==F(target[field]),(row['X'],field)
    result['status']='PASS_INDEPENDENT_ACCEPTING_C2_AND_G_COMPLETE_SCALAR'
    result['independent_G_price_totals']={key:str(sum((F(row[key]) for row in result['independent_C2_prices']),F(0)))
        for key in ('old_G_s_and_a','new_G_s','new_G_a')}
    result['independent_G_rows_checked']=33
    result['source_sha256'][str(Path(__file__).relative_to(ROOT))]=sha256(Path(__file__).read_bytes()).hexdigest()
    note=ROOT/'research/four_routes_2026_10_26/pair_transfer/ACTUAL_G_MIRROR_REPAIR.md'
    result['source_sha256'][str(note.relative_to(ROOT))]=sha256(note.read_bytes()).hexdigest()
    result['scope']='Independent full scalar and33-piece direct polynomial reconstruction for accepting C2 and actual E6 G repairs. Physical proofs and existing analytic premises are shared. No normalization discount or theta>1 claim.'
    args.output.write_text(json.dumps(result,indent=2)+'\n')
    print(result['status'],result['theta']['hi'],'closes',result['closes'],flush=True)


if __name__=='__main__':main()
