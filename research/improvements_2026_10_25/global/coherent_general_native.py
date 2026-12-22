#!/usr/bin/env python3
"""Recomplete the physical coherent39 law at an explicit finite parameter."""
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
import argparse
import json
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path[:0] = [str(HERE), str(HERE.parent/'envelopes'), str(HERE.parent/'local')]
import coherent_native as C


def produce(parameters, bands, parameter, layer_path):
    t = F(parameter)
    assert 0 < t <= F(12, 5)
    assert layer_path.resolve() == HERE.parent/'local/finite_coherent_39_general_layer.py'
    parent = C.produce(parameters, bands, HERE.parent/'local/finite_coherent_39_layer.py')
    N = C.G.N
    chamber_path = HERE.parent/'envelopes/finite_coherent39_general.py'
    chamber = N.module('native_general_coherent_chamber', chamber_path)
    layer = N.module('native_general_coherent_layer', layer_path)
    restoration_path = ROOT/'research/roadmap_2026_10_18/item03/independent_closing.py'
    restoration = N.module('native_general_old_range', restoration_path)
    construction = parent['improvements_native_construction']
    changes = {int(r['X']):r for r in construction['changes']}
    choices = {int(r['X']):r for r in parent['further_root_construction']['changes']}
    length, beta = F(parent['middle']['length']), F(parent['advance_reference_bracket']['beta'])
    for piece in parent['middle']['pieces']:
        X = int(piece['X'])
        if X not in bands:
            continue
        a, b = chamber.bound(X, t), layer.bound(X, t)
        l20 = N.block_spectrum('L20', X, length, a['full_negative_over_r'], a['positive_B'])
        l21 = N.block_spectrum('L21', X, length, b['full_negative_over_r'], b['positive_B'])
        updated = N.completion(piece['local'], beta, l20, l21)
        old_ratio, _ = restoration.root_data(X, 1, 'modular')
        entry = dict(choices[X], parameter=str(t), chamber_provider=chamber_path.stem,
            layer_provider=layer_path.stem, l20=l20, l21=l21,
            single_variance=str(N.upper(N.hi(a['single_variance']), 10**30)),
            single_ratio=str(N.upper(old_ratio*N.hi(a['range_multiplier']))),
            new_weights=updated['weights'])
        updated['further_root_law'] = {k:entry[k] for k in
            ('family', 'parameter', 'positive_floor', 'single_variance', 'single_ratio')}
        updated['further_root_law'].update(fixed_induced_halves=True, minimum_prime=X)
        piece['local'] = updated
        changes[X]['current'] = entry
        construction['parameters'][str(X)] = str(t)
        choices[X] = entry
    paths = [Path(__file__), chamber_path, layer_path,
             *map(Path, chamber.SOURCE_PATHS), *map(Path, layer.SOURCE_PATHS)]
    pins = {str(p.resolve().relative_to(ROOT)):sha256(p.read_bytes()).hexdigest() for p in paths}
    construction['source_sha256'].update(pins)
    construction['coherent39_extension'].update(parameter=str(t),
        chamber_provider=str(chamber_path.relative_to(ROOT)),
        layer_provider=str(layer_path.resolve().relative_to(ROOT)))
    construction['changes'] = [changes[X] for X in sorted(changes)]
    parent['further_root_construction']['changes'] = [choices[X] for X in sorted(choices)]
    parent['further_root_construction']['source_sha256'].update(pins)
    parent['status'] = 'PARAMETERIZED_COHERENT39_NATIVE_CANDIDATE_REQUIRING_INDEPENDENT_REPLAY'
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
    parent = produce({int(k):F(v) for k, v in json.loads(args.parameters.read_text()).items()},
                     args.bands, args.parameter, args.layer_provider.resolve())
    args.output.write_text(json.dumps(parent, indent=2)+'\n')
    for row in parent['improvements_native_construction']['changes']:
        entry = row['current']
        if entry['family'] == 'coherent_39_square':
            print('GENERAL_COHERENT39_NATIVE', row['X'], entry['parameter'],
                  entry['new_weights']['vD'], flush=True)
