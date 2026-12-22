#!/usr/bin/env python3
"""Select and exactly recheck an entire signed-star envelope table."""
from pathlib import Path
from fractions import Fraction as F
import argparse
import json
import sys
sys.dont_write_bytecode=True
from signed_higher import SignedEnvelope,FROZEN
from signed_pairs import optimize as pairs
from restoration import I
from prime_envelope import exp
from signed_pairs import recertify as recertify_pairs


def build(t,Q,author,degrees=(4,6),prefix=None):
    report=author.get('result',author)
    ledger=report['ledger'];U,S,R=(ledger[k]['hi']for k in ('U','S','R'))
    beta=F(report.get('beta',2))
    p=pairs(t,Q,U,S,R,beta=beta)
    out=dict(status='PASS_CONDITIONAL_SIGNED_ENVELOPE_TABLE',t=str(F(t)),Q=Q,
             pairs={kind:row['certificate']for kind,row in p['rows'].items()},general={},
             objective=dict(beta=str(beta),U=U,S=S,R=R))
    for degree in degrees:
        for n in range(degree+1):
            m=degree-n
            model=SignedEnvelope(n,m,Q,t)
            row=model.optimize(str(exp(I(F(U))).hi),R)
            key=f'F{n}E{m}';out['general'][key]=row['certificate']
            if prefix is not None:
                dest=Path(str(prefix)+'_'+key+'.json')
                dest.write_text(json.dumps(row,indent=2)+'\n')
            print(str(t),key,{k:float(F(row['certificate'][k]))for k in ('kappa','mass')},flush=True)
    return out


def recertify_table(Q,t,bundle):
    """Optimizer-free reconstruction from the stored rational weights.

    Returns ``pairs`` with FF/FE and ``general`` with (n,m) keys. No
    frozen numeric cap is trusted: actual-feature corrections at Q and
    every complementary-mask condition are recomputed.
    """
    t=F(t);assert t==F(bundle['t'])
    pairrows={}
    for kind,row in bundle['pairs'].items():
        if row.get('envelope_family')=='singleton-block-PSD':
            from singleton_psd_pairs import recertify as recertify_psd
            pairrows[kind]=recertify_psd(Q,t,row)
        else:
            pairrows[kind]=recertify_pairs(Q,t,{kind:row})[kind]
    general={}
    for key,row in bundle['general'].items():
        n,m=int(row['n']),int(row['m'])
        assert key==f'F{n}E{m}'
        if row.get('envelope_family')=='four-fold-singleton-block-higher':
            from four_fold_singleton_block import recertify as recertify_four_fold
            general[n,m]=recertify_four_fold(Q,t,row)
            continue
        if row.get('envelope_family')=='three-fold-singleton-block-higher':
            from three_fold_singleton_block import recertify as recertify_three_fold
            general[n,m]=recertify_three_fold(Q,t,row)
            continue
        if row.get('envelope_family')=='two-fold-singleton-block-higher':
            from two_fold_singleton_block import recertify as recertify_two_fold
            general[n,m]=recertify_two_fold(Q,t,row)
            continue
        if row.get('envelope_family')=='singleton-block-higher':
            from singleton_block_higher import recertify as recertify_block
            general[n,m]=recertify_block(Q,t,row)
            continue
        model=SignedEnvelope
        if row.get('envelope_family')=='aligned-F-full-background':
            from signed_invariant_higher import SignedInvariantEnvelope
            model=SignedInvariantEnvelope
        general[n,m]=model(n,m,Q,t).certify(row['weights'])
    general[2,0]=dict(pairrows['FF'],n=2,m=0)
    general[1,1]=dict(pairrows['FE'],n=1,m=1)
    e_only={}
    for name,row in bundle.get('E_only',{}).items():
        from e_type_envelopes import recertify_override
        e_only[name]=recertify_override(Q,name,row)
    return dict(pairs=pairrows,general=general,E_only=e_only,t=str(t),Q=int(Q))


if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('--t',required=True)
    parser.add_argument('--Q',type=int,default=25429506)
    parser.add_argument('--degree',type=int,action='append')
    parser.add_argument('--author',type=Path,default=FROZEN/'artifacts/author.json')
    parser.add_argument('--output',type=Path,required=True);args=parser.parse_args()
    result=build(F(args.t),args.Q,json.loads(args.author.read_text()),
                 degrees=tuple(args.degree or (4,6)),prefix=args.output.with_suffix(''))
    args.output.write_text(json.dumps(result,indent=2)+'\n')
