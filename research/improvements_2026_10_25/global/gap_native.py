#!/usr/bin/env python3
"""Rebuild both fixed-half inputs and all completion weights for pair tilts.

Per-band parameters are explicit inputs. This author constructor is not a
certificate: independently check the chamber, layer, restoration inputs,
completion inequalities, fresh prices, and complete scalar separately.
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
PREVIOUS = ROOT/'research/further_2026_10_25'
sys.path.insert(0, str(PREVIOUS/'global'))
import tilted_native as N


def produce(parameters, chamber_provider='finite_pair_gap_chamber'):
    assert chamber_provider in ('finite_pair_gap_chamber', 'physical_pair_interpolation')
    chamber_path = HERE.parent/'envelopes'/(chamber_provider+'.py')
    layer_path = HERE.parent/'envelopes/l21_constant_resummation.py'
    chamber = N.module('improvements_gap_chamber', chamber_path)
    layer = N.module('improvements_gap_layer', layer_path)
    collision_path = HERE.parent/'local/finite_collision_gap.py'
    collision = N.module('improvements_untilted_collision', collision_path)
    restore = N.module('improvements_gap_old_range',
        ROOT/'research/roadmap_2026_10_18/item03/independent_closing.py')
    parent_path = PREVIOUS/'global/selected_parent.json'
    parent = json.loads(parent_path.read_text())
    beta = F(parent['advance_reference_bracket']['beta'])
    length = F(parent['middle']['length'])
    plan = parent['further_root_construction']
    choices = {int(row['X']):row for row in plan['changes']}
    changes = []
    seen = set()
    used = {}
    for piece in parent['middle']['pieces']:
        X = int(piece['X'])
        previous = choices.get(X)
        if X not in parameters:
            if previous is not None:
                continue
            a = collision.prices(X)
            l20 = N.block_spectrum('L20', X, length,
                                   a['full_negative_over_r'], a['positive_B'])
            if N.hi(l20['block_d']) >= N.hi(piece['local']['spectra']['L20']['block_d']):
                continue
            l21 = piece['local']['spectra']['L21']
            before = piece['local']['weights']
            updated = N.completion(piece['local'], beta, l20, l21)
            entry = dict(X=X, Y=int(piece['Y']), family='unchanged_root', parameter='0',
                chamber_provider='finite_collision_gap', layer_provider='unchanged',
                l20=l20, l21=l21, old_weights=before, new_weights=updated['weights'])
            piece['local'] = updated
            changes.append(dict(X=X, previous_law=None, current=entry))
            used[X] = F(0)
            continue
        seen.add(X)
        t = F(parameters[X])
        assert 0 < t <= 1
        a, b = chamber.bound(X, t), layer.prices(X, t)
        l20 = N.block_spectrum('L20', X, length,
                               a['full_negative_over_r'], a['positive_B'])
        l21 = N.block_spectrum('L21', X, length,
                               b['negative_coefficient'], b['positive_B'])
        before = piece['local']['weights']
        updated = N.completion(piece['local'], beta, l20, l21)
        old_ratio, _ = restore.root_data(X, 1, 'modular')
        entry = dict(X=X, Y=int(piece['Y']), family='average_three_pair_squares',
            parameter=str(t), chamber_provider=chamber_provider,
            layer_provider='l21_constant_resummation',
            single_variance=str(N.upper(N.hi(a['single_variance']), 10**30)),
            single_ratio=str(N.upper(old_ratio*N.hi(a['range_multiplier']))),
            l20=l20, l21=l21, old_weights=before, new_weights=updated['weights'])
        updated['further_root_law'] = {k:entry[k] for k in
            ('family', 'parameter', 'single_variance', 'single_ratio')}
        updated['further_root_law'].update(fixed_induced_halves=True, minimum_prime=X)
        piece['local'] = updated
        choices[X] = entry
        changes.append(dict(X=X, previous_law=previous, current=entry))
        used[X] = t
    assert seen == set(parameters) and changes
    paths = [Path(__file__), parent_path, chamber_path, layer_path, collision_path,
        HERE.parent/'local/FINITE_COLLISION_GAP.md',
        HERE.parent/'local/COLLISION_ACTIVE_PROJECTIONS.md',
        HERE.parent/'envelopes/FINITE_PAIR_GAP_CHAMBER.md',
        HERE.parent/'envelopes/RECTANGULAR_RESIDUAL_GAP.md',
        HERE.parent/'envelopes/L21_CONSTANT_RESUMMATION.md',
        Path(restore.__file__), Path(N.__file__)]
    if chamber_provider == 'physical_pair_interpolation':
        paths += [HERE.parent/'envelopes/PHYSICAL_PAIR_INTERPOLATION.md',
                  HERE.parent/'envelopes/finite_pair_gap_chamber.py']
    pins = {str(p.relative_to(ROOT)):sha256(p.read_bytes()).hexdigest() for p in paths}
    plan['changes'] = [choices[k] for k in sorted(choices)]
    plan['source_sha256'].update(pins)
    plan['parameter'] = 'per-band'
    plan['scope'] = ('Explicit per-band laws; fresh chamber/layer completion and '
        'same-law marginal data. The former selected parameter policy is superseded '
        'by improvements_native_construction; all arithmetic must be repriced.')
    parent['improvements_native_construction'] = dict(
        status='AUTHOR_CANDIDATE_PENDING_INDEPENDENT_REPLAY', changes=changes,
        chamber_provider=chamber_provider,
        parameters={str(X):str(F(t)) for X, t in sorted(used.items())},
        requested_tilt_parameters={str(X):str(F(t)) for X, t in sorted(parameters.items())},
        source_sha256=pins)
    parent.update(status='IMPROVEMENTS_GAP_NATIVE_CANDIDATE', closing=None)
    return parent


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--parameters', type=Path, required=True,
                    help='JSON mapping existing integer band starts to rational tilts')
    ap.add_argument('--output', type=Path, required=True)
    ap.add_argument('--chamber-provider', choices=('finite_pair_gap_chamber', 'physical_pair_interpolation'),
                    default='finite_pair_gap_chamber')
    args = ap.parse_args()
    result = produce({int(k):F(v) for k, v in json.loads(args.parameters.read_text()).items()},
                     args.chamber_provider)
    args.output.write_text(json.dumps(result, indent=2)+'\n')
    for row in result['improvements_native_construction']['changes']:
        c = row['current']
        print(c['X'], c['parameter'], c['new_weights']['D'], c['new_weights']['vD'], flush=True)
