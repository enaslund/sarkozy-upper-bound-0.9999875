#!/usr/bin/env python3
"""Evaluate a complete signed-law candidate without changing any checkpoint."""
from pathlib import Path
from fractions import Fraction as F
import argparse,importlib.util,json,sys,time
sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[2];AREA=HERE.parent
spec=importlib.util.spec_from_file_location('advance_closing',HERE/'closing.py')
C=importlib.util.module_from_spec(spec);spec.loader.exec_module(C)
sys.path[:0]=[str(AREA/'local'),str(AREA/'envelopes')]
from signed_law import raw_ledgers
from build_signed_table import recertify_table
BASE=ROOT/'research/continuation_2026_10_24'

def make(source,evidence,upper,envelopes,t,sharp=False,invariant_single_error=False,invariant_orbit_error=False,piece_product_caps=False):
    provider=raw_ledgers
    if sharp:
        from signed_sharp import raw_ledgers as provider
    if source.get('advance_native_grid',{}).get('low_domain'):
        assert sharp and int(source['middle']['Q'])>=2**20
        from low_domain import raw_ledgers as provider
    raw=provider(source,t)
    checked=recertify_table(int(source['middle']['Q']),t,envelopes)
    candidate=C.Candidate
    if 'advance_reference_bracket' in source:
        spec=importlib.util.spec_from_file_location('advance_rebalanced_closing',HERE/'closing_beta.py')
        module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module)
        candidate=module.Candidate
    extra={}
    if invariant_single_error or invariant_orbit_error:
        assert 'advance_reference_bracket'in source
        extra['invariant_single_error']=True
        extra['invariant_orbit_error']=invariant_orbit_error
    if piece_product_caps:
        assert 'advance_reference_bracket'in source
        extra['piece_product_caps']=True
    return candidate(source,evidence,raw=raw,envelopes=checked,law_parameter=t,
                       upper_file=upper,**extra)

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--source',type=Path,default=BASE/'artifacts/source.json')
    p.add_argument('--evidence',type=Path,default=BASE/'artifacts/evidence.json')
    p.add_argument('--upper',type=Path,default=BASE/'artifacts/upper.json')
    p.add_argument('--envelopes',type=Path,default=AREA/'envelopes/signed_t3_10.json')
    p.add_argument('--t',default='3/10');p.add_argument('--a',default='4066280877/5000000000000')
    p.add_argument('--anchor');p.add_argument('--K',type=int,default=953299)
    p.add_argument('--optimize-K',action='store_true');p.add_argument('--sharp',action='store_true');p.add_argument('--output',type=Path,required=True)
    p.add_argument('--invariant-single-error',action='store_true')
    p.add_argument('--invariant-orbit-error',action='store_true')
    p.add_argument('--piece-product-caps',action='store_true')
    args=p.parse_args();start=time.monotonic()
    read=lambda path:json.loads(path.read_text())
    case=make(read(args.source),read(args.evidence),args.upper,read(args.envelopes),F(args.t),args.sharp,args.invariant_single_error,args.invariant_orbit_error,args.piece_product_caps)
    value=case.evaluate(F(args.a),args.K,restoration_anchor=F(args.anchor or args.a))
    if args.optimize_K:
        optimum=C.optimize_index(value);value=case.evaluate(F(args.a),int(optimum['best']),restoration_anchor=F(args.anchor or args.a))
    else:optimum=None
    args.output.write_text(json.dumps(dict(result=value,index_optimum=optimum,local_variant='sharp'if args.sharp else 'initial',seconds=time.monotonic()-start),indent=2)+'\n')
    print('CONDITIONAL_SIGNED',args.t,args.a,'K',value['K'],'Theta',value['theta']['hi'],flush=True)
