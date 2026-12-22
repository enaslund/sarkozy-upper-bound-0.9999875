#!/usr/bin/env python3
"""Complete native weights for a finite square-tilted root candidate.

This constructor does not promote its local proof inputs or scalar result.
Every changed row retains the original F/E conditional laws and rebuilds
all thirteen completion inequalities and all assigned coefficients.
"""
from copy import deepcopy
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
import argparse
import importlib.util
import json
import sys
sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
AREA = HERE.parent
BASE = ROOT/'research/advance_2026_10_24'
sys.path.insert(0, str(ROOT/'research/push_2026_10_24/tools'))
from prime_envelope import I, exp


def module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    value = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(value)
    return value


def upper(x, scale=10**12):
    x = F(x)
    return F(-((-x.numerator*scale)//x.denominator), scale)


def hi(x):
    if isinstance(x, dict):
        return F(x.get('exact_hi', x['hi']))
    return F(x.hi if hasattr(x, 'hi') else x)


def assigned(x):
    x = str(F(x))
    return dict(lo=x, hi=x)


def completion(local, beta, l20, l21):
    z = deepcopy(local)
    spectra = z['spectra']
    spectra['L20'], spectra['L21'] = l20, l21
    caps = {k:hi(v['block_d']) for k, v in spectra.items()}
    rows = z['rows']
    D = upper(caps['L20']); S = D
    R = upper(hi(rows['2']['f'])*D+hi(rows['2']['h'])*S)
    C = R*R/S
    vl = upper(caps['L21'])
    vd = upper(max(2*D*caps['F21']/beta, vl*caps['L10']))
    vs = upper(max(vd, 2*S*caps['E21']))
    vr = upper(max(hi(rows['1']['f'])*vd+hi(rows['1']['h'])*vs,
                   R*caps['E21']))
    vc = upper(max(vr*vr/vs, C*caps['E21']))
    weights = dict(D=D,S=S,R=R,C=C,vL=vl,vD=vd,vS=vs,vR=vr,vC=vc)
    gates = [(D,caps['L20']), (S,D),
             (R,hi(rows['2']['f'])*D+hi(rows['2']['h'])*S), (C*S,R*R),
             (vd,caps['L10']*vl), (vs,vd),
             (vr,hi(rows['1']['f'])*vd+hi(rows['1']['h'])*vs), (vc*vs,vr*vr),
             (vl,caps['L21']), (vd,D*caps['F21']), (vs,2*S*caps['E21']),
             (vr,R*caps['E21']), (vc,C*caps['E21'])]
    assert len(gates)==13 and all(a>=b for a,b in gates)
    assert beta*vd>=2*D*caps['F21']
    q = F(1,z['Q'])
    pol = hi(z['polarization_coefficient'])
    gs = sum(hi(v['coefficient']) for v in z['G'])
    coefficients = dict(U0_2=2*beta*vd,
        U0_3=2*vd*pol+12*S/(1-3*q), positive2=4*vd, positive3=2*vd*pol,
        S2=2*D*hi(z['F']['symmetric_coefficient'])+2*S*hi(z['E']['symmetric_coefficient']),
        A2=2*D*hi(z['F']['skew_coefficient'])+2*S*hi(z['E']['skew_coefficient']),
        S3=R*gs+2*C+6*vr+2*vd*pol, A3=R*gs, S4=2*vc,
        first_norm3=2*(vs+vd)*hi(z['single_stage_folded_E']['coefficient']),
        collision4=F(0), variation2=4*(vs+vd))
    z.update({k:assigned(v) for k,v in coefficients.items()})
    z['weights'] = {k:str(v) for k,v in weights.items()}
    z['gates'] = dict(status='PASS', completion_and_reserved_gates=13,
                      beta_protection=True, changed_root_law=True)
    return z


def block_spectrum(name, X, length, g, B):
    g, B = upper(hi(g)), upper(hi(B))
    assert (I(g)/I(X).sqrt()).hi < 1
    inflation = exp(I(B)*length/(X*I(X).ln()))
    cap = I(g)*inflation
    return dict(name=name,Q=X,threshold=X,length=str(length),prime_class=3,
        clean_g=str(g),positive_B=assigned(B),block_inflation=inflation.record(),
        block_d=cap.record(),further_positive_pair_square=True)


def produce(minimum_power):
    chamber_path = AREA/'envelopes/finite_l20_average_square.py'
    layer_path = AREA/'local/check_l21_pair_square_tilt.py'
    chamber = module('further_chamber_native',chamber_path)
    layer = module('further_layer_native',layer_path)
    oldrestore = module('further_old_root_range',
                        ROOT/'research/roadmap_2026_10_18/item03/independent_closing.py')
    parent_path = BASE/'artifacts/parent.json'
    parent = json.loads(parent_path.read_text())
    beta = F(parent['advance_reference_bracket']['beta'])
    length = F(parent['middle']['length'])
    changes = []
    for piece in parent['middle']['pieces']:
        X = int(piece['X'])
        if X < 2**minimum_power:
            continue
        a = chamber.bound(X, F(1)); b = layer.prices(X)
        l20 = block_spectrum('L20',X,length,a['full_negative_over_r'],a['positive_B'])
        l21 = block_spectrum('L21',X,length,b['negative_coefficient'],b['positive_B'])
        updated = completion(piece['local'],beta,l20,l21)
        before, after = piece['local']['weights'], updated['weights']
        # Retain a coherent new law only where its main completion cost improves.
        if not (F(after['D'])<F(before['D']) and F(after['vD'])<=F(before['vD'])):
            continue
        old_ratio, _ = oldrestore.root_data(X,1,'modular')
        record = dict(X=X,Y=int(piece['Y']),parameter='1',
            single_variance=str(upper(hi(a['single_variance']),scale=10**30)),
            single_ratio=str(upper(old_ratio*hi(a['range_multiplier']))),
            l20=l20,l21=l21,old_weights=before,new_weights=after)
        updated['further_root_law'] = dict(
            family='average_three_pair_squares',parameter='1',
            fixed_induced_halves=True, single_variance=record['single_variance'],
            single_ratio=record['single_ratio'],minimum_prime=X)
        piece['local'] = updated
        changes.append(record)
    assert changes, 'No endpoint passed the coherent completion selection.'
    parent['status'] = 'FINITE_TILTED_ROOT_NATIVE_CANDIDATE_PENDING_GLOBAL_REVIEW'
    parent['closing'] = None
    paths = [Path(__file__),parent_path,chamber_path,layer_path,
             AREA/'envelopes/FINITE_L20_AVERAGE_SQUARE.md',
             AREA/'local/L21_PAIR_SQUARE_TILT.md',
             HERE/'TILTED_ROOT_RESTORATION.md',HERE/'tilted_root_restoration.py',
             Path(oldrestore.__file__)]
    parent['further_root_construction'] = dict(
        status='CANDIDATE_NATIVE_COMPLETION_REQUIRING_INDEPENDENT_REVIEW',
        parameter='1',minimum_power=minimum_power,changes=changes,
        source_sha256={str(p.relative_to(ROOT)):sha256(p.read_bytes()).hexdigest()
                       for p in paths},
        scope='Both fixed-half spectral inputs, all completion weights and new restoration data. Existing F/E laws and finite prime partitions are retained; all arithmetic charges must be recomputed.')
    return parent


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--minimum-power',type=int,default=35)
    parser.add_argument('--output',type=Path,required=True)
    args = parser.parse_args()
    result = produce(args.minimum_power)
    args.output.write_text(json.dumps(result,indent=2)+'\n')
    for row in result['further_root_construction']['changes']:
        print(row['X'],row['old_weights']['D'],row['new_weights']['D'],
              row['new_weights']['vL'],flush=True)
