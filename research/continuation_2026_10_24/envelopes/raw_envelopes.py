#!/usr/bin/env python3
"""Q-parameterized exact positive envelopes for independent raw arm prices.

Defaults use the already proved actual-feature bounds. Callers may pass
stronger separately proved rho/frame caps; that assertion stays explicit.
All arrays below have arm parameter Z=1 and zero local remainder included.
"""
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
import argparse
import hashlib
import importlib.util
import json
import sys
sys.dont_write_bytecode=True
ROOT=Path(__file__).resolve().parents[3]
FROZEN=ROOT/'research/push_2026_10_24'
sys.path.insert(0,str(FROZEN/'further_search'))
from check_features import correlations
from general_envelopes import improve


def load(name,path):
    spec=importlib.util.spec_from_file_location(name,path)
    module=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def upward(value,denominator):
    value=F(value)
    return F(-((-value*denominator).__floor__()),denominator)


def feature_caps(Q):
    assert int(Q)==Q and Q>=2**24
    bounds=correlations(Q)
    return upward(bounds['rho01'],10**18),upward(bounds['frame'],10**12)


@lru_cache(maxsize=32)
def table(Q=39903170,rho=None,frame=None,fe_weights=None,frame_e=None):
    """Return exact raw κ/M rows; calls with identical arguments are cached.

    `fe_weights`, if supplied, is a six-tuple in raw Z=1 normalization.
    `frame_e` may supply a separately proved matching feature-frame cap.
    The default is the completed optimum homogeneously rescaled to Z=1.
    """
    Q=int(Q)
    derived_rho,derived_frame=feature_caps(Q)
    rho=derived_rho if rho is None else F(rho)
    frame=derived_frame if frame is None else F(frame)
    assert 0<=rho<1 and frame>=1
    env=load('continuation_raw_array',FROZEN/'tools/envelopes.py')
    env.Z=F(1)
    env.RHO=rho
    env.RHO_E=F(1,Q-1)
    env.ETA=2*rho/(1-rho*rho)
    env.GF=frame
    env.GE=1+2*env.RHO_E if frame_e is None else F(frame_e)
    assert env.GE>=1
    if fe_weights is None:
        old=json.loads((FROZEN/'further_search/final_search.json').read_text())
        old_z=F('1.000001')/(F(old['parameters']['ra'])*F('.9720707'))
        fe_weights=tuple(F(w)/old_z for w in old['parameters']['mixed']['weights'])
    else:
        fe_weights=tuple(map(F,fe_weights))
    fe=env.mixed_pair(fe_weights)
    fe.pop('remainder',None)
    rows=[]
    for degree in (2,4,6):
        for n in range(1,degree+1):
            row=improve(env,n,degree-n)
            row.pop('remainder',None)
            rows.append(row)
    em=load('continuation_raw_matching',FROZEN/'further_search/e_envelopes.py')
    em.GE=env.GE
    # Pair finite reflection proof: use the old rational weights but compute
    # exact caps at this Q instead of relying on its old displayed constants.
    pairs=em.matching_pairs()
    even=[em.even_matching(degree,zeta='0') for degree in (4,6)]
    for row in even:
        row.pop('remainder',None)
    return dict(status='PASS_RAW_POSITIVE_ENVELOPES',Q=Q,Z='1',
                rho_pair=str(rho),frame_F=str(frame),frame_E=str(env.GE),
                eta_pair=str(env.ETA),feature_caps_overridden=(
                    rho!=derived_rho or frame!=derived_frame or frame_e is not None),
                general=rows,mixed=fe,matching_pairs=pairs,even_matching=even,
                source_sha256={str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest()
                    for p in (Path(__file__),FROZEN/'tools/envelopes.py',
                     FROZEN/'further_search/general_envelopes.py',
                     FROZEN/'further_search/e_envelopes.py',
                     FROZEN/'further_search/check_features.py',
                     FROZEN/'further_search/final_search.json')})


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--Q',type=int,default=39903170)
    args=parser.parse_args()
    result=table(args.Q)
    Path(__file__).with_name(f'raw_envelopes_Q{args.Q}.json').write_text(
        json.dumps(result,indent=2)+'\n')
    print(result['status'],args.Q)
    print('mixed',float(F(result['mixed']['kappa'])),
          float(F(result['mixed']['invariant_kappa'])),float(F(result['mixed']['mass'])))
