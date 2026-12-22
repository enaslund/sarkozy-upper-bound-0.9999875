#!/usr/bin/env python3
"""Exact positive pair envelopes for the new signed zero-symmetric family.

The conditional local interface is a center-H0 star with arm norms
(1,t,1-t) in H1,H2,K12 and the frozen physical reflection. Only this
operator interface is assumed here; signed-law and block validity are
separate premises owned by the local proof.
"""
from fractions import Fraction as F
from pathlib import Path
import argparse
import json
import sys
sys.dont_write_bytecode=True
ROOT=Path(__file__).resolve().parents[3]
FROZEN=ROOT/'research/continuation_2026_10_24'
sys.path[:0]=[str(FROZEN/'envelopes')]
from three_arm_pairs import Pair
from envelope_domain import feature_bounds


def optimize(t,Q,U,S,R,seed=None,beta=2):
    from restoration import I
    from prime_envelope import exp
    t=F(t);assert 0<=t<=1
    beta=F(beta);assert 1<=beta<=2
    feature=feature_bounds(Q);e=exp(I(F(U)));background=exp((I(F(U))-I(F(S))/4)/beta)
    out={}
    for kind in ('FF','FE'):
        pair=Pair(kind,(1,t,1-t),rho=F(feature['rho_pair']),graph=feature)
        previous=seed.get(kind)if seed else None
        start=previous['weights']if previous else None
        row=pair.optimize(str(e.hi),str(background.hi),str(R),start=start)
        out[kind]=row
    return dict(status='PASS_CONDITIONAL_SIGNED_PAIR_ENVELOPES',t=str(t),Q=Q,
                arms=['1',str(t),str(1-t)],rows=out,
                premise='The separately proved signed whole-block leading star has these arm norms in the same actual features, with the same physical reflection. No local-law proof is inferred from these finite gates.')


def recertify(Q,t,rows):
    t=F(t);assert 0<=t<=1
    feature=feature_bounds(Q)
    return {kind:Pair(kind,(1,t,1-t),rho=F(feature['rho_pair']),graph=feature).certify(
        rows[kind]['weights'])for kind in rows}


if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('--output',type=Path,required=True)
    parser.add_argument('--t',action='append');parser.add_argument('--Q',type=int,default=25429506)
    args=parser.parse_args();author=json.loads((FROZEN/'artifacts/author.json').read_text())
    ledger=author['ledger'];rows=[];seed=None
    for t in args.t or ['0','1/10','1/5','3/10','2/5','1/2','3/5']:
        row=optimize(t,args.Q,ledger['U']['hi'],ledger['S']['hi'],ledger['R']['hi'],seed=seed)
        rows.append(row);seed={kind:r['certificate']for kind,r in row['rows'].items()}
        print(t,{kind:{k:float(F(r['certificate'][k]))for k in ('kappa','invariant_kappa','mass')}
                 for kind,r in row['rows'].items()},flush=True)
        args.output.write_text(json.dumps(dict(rows=rows),indent=2)+'\n')
