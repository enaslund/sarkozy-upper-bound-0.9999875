#!/usr/bin/env python3
"""Conditional full-scalar diagnostic for an unfinished theta>1 interface.

Changes only the restoration lower formula and density-dependent wrap.
No selected design is edited, and missing selected-law/induction hypotheses
are NOT certified by evaluating this diagnostic.
"""
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
import argparse
import json
import sys
import time

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
sys.dont_write_bytecode=True
sys.path.insert(0,str(ROOT/'research/improvements_2026_10_25/global'))
import reclose as R


def new_restore(C,h,M,chi):
    from restoration import I,maximum
    C,h,M,chi=map(I,(C,h,M,chi))
    ell=maximum(0,1-(C-1)*h)
    assert C.lo>=1 and M.lo>=1 and chi.lo>=0
    if ell.hi==0:return I(0)
    if chi.hi==0:return ell
    root=(ell-(chi*((1+chi)*C**2-ell**2)).sqrt())/(1+chi)
    return maximum(0,ell/M,root)


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--density',default='26/25')
    parser.add_argument('--output',type=Path,default=HERE/'density_restoration_diagnostic.json')
    args=parser.parse_args()
    started=time.monotonic()
    read=lambda p:json.loads(p.read_text())
    base=ROOT/'research/push_2026_10_25'
    design=read(base/'design.json')
    paths={k:(base/v).resolve() for k,v in design['inputs'].items()}
    density=F(args.density);a=F(design['a']);K=int(design['K'])
    assert 1<density<=F(26117,25000)
    case=R.BASE.make(read(paths['source']),read(paths['evidence']),paths['upper'],
                     read(paths['envelopes']),F(design['law_parameter']))
    import restoration
    import piece_cap_restoration
    old=restoration.restore
    restoration.restore=new_restore
    piece_cap_restoration.restore=new_restore
    try:
        value=R.replace_index(case.evaluate(a,K,restoration_anchor=a))
    finally:
        restoration.restore=old
        piece_cap_restoration.restore=old
    I=R.I
    interval=lambda x:I(x['lo'],x['hi'])
    B,S,A,RI=(interval(value['ledger'][k]) for k in ('B','S','A','RI'))
    newW=B*(S+A).exp()*((1+RI/2*(-(1-density/36)*I(K).ln()).exp())**6-1)
    closing=interval(value['theta'])-interval(value['components']['W'])+newW
    value['components']['W']=newW.record()
    value['theta']=closing.record()
    result=dict(status='CONDITIONAL_DENSITY_INTERFACE_FULL_SCALAR_DIAGNOSTIC',
                density_exponent=str(density),a=str(a),K=K,
                hypothetical_epsilon=str(a/(72-density)),
                closing=closing.record(),full=value,
                scope='Only the L2 restoration formula and density wrap are substituted. Coupled selected-law induction and every use of restoration remain proof obligations. This is not an exponent certificate.',
                source_sha256={str(p.relative_to(ROOT)):sha256(p.read_bytes()).hexdigest()
                               for p in (Path(__file__),base/'design.json',*paths.values())},
                seconds=time.monotonic()-started)
    args.output.write_text(json.dumps(result,indent=2)+'\n')
    print(result['status'], 'Theta=', closing.record()['hi'],flush=True)


if __name__=='__main__':main()
