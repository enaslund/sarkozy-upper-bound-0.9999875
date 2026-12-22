#!/usr/bin/env python3
"""Candidate native extension using the separately proved39-trace law.

This constructor does not certify its inputs. Both independent finite
cut replays, all native gates and the complete scalar are still required.
"""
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
import gap_native as G


def produce(parameters, bands, layer_path):
    N = G.N
    result = G.produce(parameters, 'physical_pair_interpolation')
    chamber_path = HERE.parent/'envelopes/finite_coherent39_chamber.py'
    chamber = N.module('coherent39_native_chamber', chamber_path)
    layer = N.module('coherent39_native_layer', layer_path)
    restoration_path = ROOT/'research/roadmap_2026_10_18/item03/independent_closing.py'
    restoration = N.module('coherent39_native_old_range', restoration_path)
    length = F(result['middle']['length'])
    beta = F(result['advance_reference_bracket']['beta'])
    construction = result['improvements_native_construction']
    choices = {int(row['X']):row for row in result['further_root_construction']['changes']}
    selected = []
    for piece in result['middle']['pieces']:
        X = int(piece['X'])
        if X not in bands:
            continue
        a, b = chamber.bound(X), layer.bound(X)
        l20 = N.block_spectrum('L20', X, length, a['full_negative_over_r'], a['positive_B'])
        l21 = N.block_spectrum('L21', X, length, b['full_negative_over_r'], b['positive_B'])
        before = piece['local']['weights']
        updated = N.completion(piece['local'], beta, l20, l21)
        old_ratio, _ = restoration.root_data(X, 1, 'modular')
        entry = dict(X=X, Y=int(piece['Y']), family='coherent_39_square', parameter='12/5',
            positive_floor='1/100', chamber_provider='finite_coherent39_chamber',
            layer_provider=layer_path.stem, l20=l20, l21=l21,
            single_variance=str(N.upper(N.hi(a['single_variance']), 10**30)),
            single_ratio=str(N.upper(old_ratio*N.hi(a['range_multiplier']))),
            old_weights=before, new_weights=updated['weights'])
        updated['further_root_law'] = {k:entry[k] for k in
            ('family', 'parameter', 'positive_floor', 'single_variance', 'single_ratio')}
        updated['further_root_law'].update(fixed_induced_halves=True, minimum_prime=X)
        piece['local'] = updated
        construction['changes'] = [r for r in construction['changes'] if int(r['X']) != X]
        construction['changes'].append(dict(X=X, previous_law=choices.get(X), current=entry))
        construction['parameters'][str(X)] = '12/5'
        choices[X] = entry
        selected.append(X)
    assert set(selected) == set(bands) and selected
    paths = [Path(__file__), chamber_path, layer_path, restoration_path,
        HERE.parent/'local/check_coherent_39_all_cuts.py',
        HERE.parent/'local/COHERENT_39_ALL_CUTS.md']
    for module in (chamber, layer):
        # Providers list all proof dependencies; no hash is silently skipped.
        paths.extend(Path(p) for p in module.SOURCE_PATHS)
    pins = {str(p.resolve().relative_to(ROOT)):sha256(p.read_bytes()).hexdigest() for p in paths}
    construction['source_sha256'].update(pins)
    construction['coherent39_extension'] = dict(bands=sorted(selected),
        layer_provider=str(layer_path.resolve().relative_to(ROOT)))
    construction['changes'].sort(key=lambda r:int(r['X']))
    result['further_root_construction']['changes'] = [choices[X] for X in sorted(choices)]
    result['further_root_construction']['source_sha256'].update(pins)
    result['status'] = 'COHERENT39_NATIVE_CANDIDATE_REQUIRING_INDEPENDENT_REPLAY'
    return result


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--parameters', type=Path, required=True)
    ap.add_argument('--bands', type=int, nargs='+', default=[2**45])
    ap.add_argument('--layer-provider', type=Path, required=True)
    ap.add_argument('--output', type=Path, required=True)
    args = ap.parse_args()
    result = produce({int(k):F(v) for k, v in json.loads(args.parameters.read_text()).items()},
                     args.bands, args.layer_provider.resolve())
    args.output.write_text(json.dumps(result, indent=2)+'\n')
    for row in result['improvements_native_construction']['changes']:
        c = row['current']
        if c['family'] == 'coherent_39_square':
            print('COHERENT39_NATIVE', row['X'], c['old_weights']['vD'],
                  c['new_weights']['vD'], flush=True)
