#!/usr/bin/env python3
"""Complete the refined per-band parameters of both positive root families."""
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
import argparse
import json
import sys
sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parent))
import tilted_native as OLD


def produce(minimum_power=35, square_power=45, parameter=F(51,40), first_parameter=F(3,4)):
    chamber_path=OLD.AREA/'envelopes/finite_l20_square_average.py'
    layer_path=OLD.AREA/'local/check_l21_square_average.py'
    chamber=OLD.module('further_mixed_chamber_native',chamber_path)
    layer=OLD.module('further_mixed_layer_native',layer_path)
    old_layer=OLD.module('further_individual_layer_native',
                         OLD.AREA/'local/check_l21_pair_square_tilt.py')
    general_layer=OLD.module('further_general_layer_native',
                             OLD.AREA/'local/check_l21_general_square.py')
    restore=OLD.module('further_mixed_old_root_range',
        OLD.ROOT/'research/roadmap_2026_10_18/item03/independent_closing.py')
    original=json.loads((OLD.BASE/'artifacts/parent.json').read_text())
    parent=json.loads(json.dumps(original))
    originals={int(p['X']):p for p in original['middle']['pieces']}
    changes={}
    beta=F(parent['advance_reference_bracket']['beta'])
    length=F(parent['middle']['length']); replaced=[]
    for piece in parent['middle']['pieces']:
        X=int(piece['X'])
        if X<2**minimum_power:continue
        selected_parameter=first_parameter if X==2**36 else F(1)
        a=chamber.OLD.bound(X,selected_parameter)
        b=general_layer.prices(X,selected_parameter) if X==2**36 else old_layer.prices(X)
        family='average_three_pair_squares'
        if X>=2**square_power:
            mixed_a=chamber.bound(X,parameter);mixed_b=layer.prices(X,parameter)
            if OLD.hi(mixed_a['full_negative_over_r'])<OLD.hi(a['full_negative_over_r']):
                a,b=mixed_a,mixed_b
                family='square_of_average_pair_scores';selected_parameter=parameter
        l20=OLD.block_spectrum('L20',X,length,a['full_negative_over_r'],a['positive_B'])
        l21=OLD.block_spectrum('L21',X,length,b['negative_coefficient'],b['positive_B'])
        updated=OLD.completion(originals[X]['local'],beta,l20,l21)
        before=piece['local']['weights'];after=updated['weights']
        if not(F(after['D'])<F(before['D']) and F(after['vD'])<=F(before['vD'])):
            continue
        ratio,_=restore.root_data(X,1,'modular')
        record=dict(X=X,Y=int(piece['Y']),family=family,
            parameter=str(selected_parameter),single_variance=str(OLD.upper(OLD.hi(a['single_variance']),10**30)),
            single_ratio=str(OLD.upper(ratio*OLD.hi(a['range_multiplier']))),
            l20=l20,l21=l21,old_weights=originals[X]['local']['weights'],new_weights=after)
        updated['further_root_law']={k:record[k] for k in
            ('family','parameter','single_variance','single_ratio')}
        updated['further_root_law'].update(fixed_induced_halves=True,minimum_prime=X)
        piece['local']=updated;changes[X]=record
        if family=='square_of_average_pair_scores':replaced.append(X)
    assert replaced,'No square-of-average endpoint improved the complete construction.'
    plan=dict(status='CANDIDATE_NATIVE_COMPLETION_REQUIRING_INDEPENDENT_REVIEW',
                parameter='per-band',minimum_power=minimum_power,square_minimum_power=square_power,
                square_parameter=str(parameter),square_band_starts=replaced,
                first_parameter=str(first_parameter),first_band_start=2**36,
                changes=[changes[X] for X in sorted(changes)])
    paths=[Path(__file__),Path(OLD.__file__),OLD.BASE/'artifacts/parent.json',
           Path(chamber.OLD.__file__),Path(old_layer.__file__),Path(restore.__file__),
           OLD.AREA/'envelopes/FINITE_L20_AVERAGE_SQUARE.md',
           OLD.AREA/'local/L21_PAIR_SQUARE_TILT.md',
           OLD.HERE/'TILTED_ROOT_RESTORATION.md',OLD.HERE/'tilted_root_restoration.py',
           OLD.HERE/'MIXED_ROOT_RESTORATION.md',
           chamber_path,layer_path,Path(general_layer.__file__),
           OLD.AREA/'local/L21_GENERAL_SQUARE.md',
           OLD.AREA/'envelopes/FINITE_L20_SQUARE_AVERAGE.md',
           OLD.AREA/'local/MIXED_PAIR_SQUARES.md',
           OLD.AREA/'local/L21_SQUARE_AVERAGE.md']
    plan['source_sha256']={str(p.relative_to(OLD.ROOT)):sha256(p.read_bytes()).hexdigest()
                          for p in paths}
    plan['scope']='Both fixed-half spectral inputs, complete weights and new restoration for each positive family; existing F/E laws and finite partitions retained, all charges recomputed.'
    parent.update(status='FINITE_MIXED_ROOT_NATIVE_CANDIDATE_PENDING_GLOBAL_REVIEW',
                  closing=None,further_root_construction=plan)
    return parent


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--minimum-power',type=int,default=35)
    parser.add_argument('--square-power',type=int,default=45)
    parser.add_argument('--parameter',default='51/40')
    parser.add_argument('--first-parameter',default='3/4')
    parser.add_argument('--output',type=Path,required=True)
    args=parser.parse_args()
    result=produce(args.minimum_power,args.square_power,F(args.parameter),F(args.first_parameter))
    args.output.write_text(json.dumps(result,indent=2)+'\n')
    for c in result['further_root_construction']['changes']:
        print(c['X'],c['family'],c['parameter'],c['new_weights']['D'],c['new_weights']['vL'],flush=True)
