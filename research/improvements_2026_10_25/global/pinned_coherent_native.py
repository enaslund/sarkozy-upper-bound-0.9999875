#!/usr/bin/env python3
"""Recomplete the unchanged coherent law with its pin-specific deletion price."""
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
import argparse
import json
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(HERE))
import coherent_general_native as G


def produce(parameters, bands, parameter, layer_path):
    parent = G.produce(parameters, bands, parameter, layer_path)
    N = G.C.G.N
    provider_path = HERE.parent/'envelopes/finite_coherent39_pin_refinement.py'
    provider = N.module('native_pin_refined_coherent', provider_path)
    construction = parent['improvements_native_construction']
    changes = {int(row['X']):row for row in construction['changes']}
    choices = {int(row['X']):row for row in parent['further_root_construction']['changes']}
    length, beta = F(parent['middle']['length']), F(parent['advance_reference_bracket']['beta'])
    for piece in parent['middle']['pieces']:
        X = int(piece['X'])
        if X not in bands:
            continue
        row = provider.bound(X, F(parameter))
        l20 = N.block_spectrum('L20', X, length, row['full_negative_over_r'], row['positive_B'])
        l21 = piece['local']['spectra']['L21']
        updated = N.completion(piece['local'], beta, l20, l21)
        entry = dict(choices[X], chamber_provider=provider_path.stem,
                     l20=l20, new_weights=updated['weights'])
        assert entry['single_variance'] == str(N.upper(N.hi(row['single_variance']), 10**30))
        # This is exactly the same law and parameter, with retained marginal
        # and upper spectral prices. Only its lower order has improved.
        assert updated['further_root_law'] == piece['local']['further_root_law']
        piece['local'] = updated
        changes[X]['current'] = entry
        choices[X] = entry
    paths = [Path(__file__), provider_path, *map(Path, provider.SOURCE_PATHS)]
    pins = {str(p.resolve().relative_to(ROOT)):sha256(p.read_bytes()).hexdigest() for p in paths}
    construction['source_sha256'].update(pins)
    construction['coherent39_extension'].update(single_pin_refinement=True,
        chamber_provider=str(provider_path.relative_to(ROOT)))
    construction['changes'] = [changes[X] for X in sorted(changes)]
    parent['further_root_construction']['changes'] = [choices[X] for X in sorted(choices)]
    parent['further_root_construction']['source_sha256'].update(pins)
    parent['status'] = 'PIN_REFINED_COHERENT39_NATIVE_CANDIDATE_REQUIRING_INDEPENDENT_REPLAY'
    return parent


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--parameters', type=Path, required=True)
    ap.add_argument('--bands', type=int, nargs='+', default=[2**45])
    ap.add_argument('--parameter', default='3337/2048')
    ap.add_argument('--layer-provider', type=Path,
                    default=HERE.parent/'local/finite_coherent_39_general_layer.py')
    ap.add_argument('--output', type=Path, required=True)
    args = ap.parse_args()
    result = produce({int(k):F(v) for k, v in json.loads(args.parameters.read_text()).items()},
                     args.bands, args.parameter, args.layer_provider.resolve())
    args.output.write_text(json.dumps(result, indent=2)+'\n')
    for change in result['improvements_native_construction']['changes']:
        row = change['current']
        if row['family'] == 'coherent_39_square':
            print('PIN_REFINED_COHERENT_NATIVE', row['X'], row['parameter'],
                  row['new_weights']['vD'], flush=True)
