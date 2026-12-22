#!/usr/bin/env python3
"""Outward complete scalar search with the finite p-adic index moment.

The frozen complete author/reviewer assemblies remain read-only. The
index and wrap terms are explicitly replaced after each full assembly.
Local construction and analytic interface checks remain separate gates.
"""
from copy import deepcopy
from fractions import Fraction as F
from hashlib import sha256
from math import comb
from pathlib import Path
import argparse
import importlib.util
import json
import sys
import time

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
PREVIOUS = ROOT/'research/further_2026_10_25'
sys.path.insert(0, str(HERE))
spec = importlib.util.spec_from_file_location('improvements_complete_scalar', HERE/'scalar_adapters.py')
BASE = importlib.util.module_from_spec(spec)
spec.loader.exec_module(BASE)
import padic_moment as PADIC
I = PADIC.I


def interval(record):
    return I(record['lo'], record['hi'])


def replace_index(result):
    output = deepcopy(result)
    a, Q, K = F(result['a']), int(result['Q']), int(result['K'])
    certificate = PADIC.evaluate(a, Q, K)
    moment = I(F(certificate['operative_upper']))
    B, S, A, T = (interval(result['ledger'][key]) for key in ('B', 'S', 'A', 'T'))
    J = B*T.exp()*(moment/2)**6
    W = B*(S+A).exp()*((1+moment/2*(-F(35, 36)*I(K).ln()).exp())**6-1)
    theta = (interval(result['theta'])-interval(result['components']['J'])
             -interval(result['components']['W'])+J+W)
    output['ledger']['RI'] = moment.record()
    output['components'].update(J=J.record(), W=W.record())
    output['theta'] = theta.record()
    output['status'] = 'COMPLETE_PADIC_SCALAR_PENDING_CONSTRUCTION_REVIEW'
    output['finite_padic_index'] = certificate
    return output


def independent(source, evidence, upper, a, K, bundle, parameter):
    old, provenance, reviewer = BASE.independent_check(
        source, evidence, upper, a, K, bundle, parameter)
    # This provider uses a separate odd-only sieve and rational arithmetic.
    import check_padic_moment as CHECK
    cap, enclosure = CHECK.cap(a, int(source['middle']['Q']), K)
    moment = I(cap)
    ledger = old['ledger']
    B, S, A, T, L = (interval(ledger[k]) for k in ('B', 'S', 'A', 'T', 'L'))
    components = old['components']
    E, PF, PQ, error = (interval(components[k]) for k in
                       ('E', 'positive_mean', 'extra_mean', 'mean_error'))
    J = B*T.exp()*moment**6/64
    x = moment*(-F(35, 36)*I(K).ln()).exp()/2
    W = B*(S+A).exp()*sum((comb(6, j)*x**j for j in range(1, 7)), I(0))
    theta = (63*(L+E)+error-PF-PQ)/64+J+W
    old['ledger']['RI'] = moment.record()
    old['components'].update(J=J.record(), W=W.record())
    old['theta'] = theta.record()
    old['closes'] = theta.hi < 1
    old['status'] = 'PASS_INDEPENDENT_COMPLETE_PADIC_SCALAR'
    old['finite_padic_index'] = dict(operative_upper=str(cap),
        rational_interval=dict(lo=str(enclosure.lo), hi=str(enclosure.hi)))
    return old, provenance, reviewer


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--source', type=Path, default=HERE/'resummation_L570_source.json')
    parser.add_argument('--evidence', type=Path, default=HERE/'resummation_L570_charges.json')
    parser.add_argument('--low', default='887239883/1000000000000')
    parser.add_argument('--high', default='.0008873')
    parser.add_argument('--steps', type=int, default=3)
    parser.add_argument('--digits', type=int, default=13)
    parser.add_argument('--independent', action='store_true')
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    started = time.monotonic()
    design = json.loads((PREVIOUS/'design.json').read_text())
    paths = {k:PREVIOUS/v for k, v in design['inputs'].items()}
    paths.update(source=args.source.resolve(), evidence=args.evidence.resolve())
    read = lambda p:json.loads(p.read_text())
    source, evidence, bundle = (read(paths[k]) for k in ('source', 'evidence', 'envelopes'))
    parameter = F(design['law_parameter'])
    case = BASE.make(source, evidence, paths['upper'], bundle, parameter)
    history = []
    def point(a):
        first = replace_index(case.evaluate(a, restoration_anchor=a))
        optimum = BASE.E.C.optimize_index(first)
        value = replace_index(case.evaluate(a, int(optimum['best']), restoration_anchor=a))
        history.append(dict(a=str(a), K=value['K'], theta=value['theta']))
        print('PADIC_POINT', a, value['K'], value['theta']['hi'], flush=True)
        return value, optimum
    lo, hi = F(args.low), F(args.high)
    left, optimum = point(lo)
    right, _ = point(hi)
    assert F(left['theta']['hi']) < 1 < F(right['theta']['lo'])
    lattice = 10**args.digits
    for _ in range(args.steps):
        yl, yr = F(left['theta']['hi']), F(right['theta']['hi'])
        proposal = lo+(hi-lo)*(1-yl)/(yr-yl)
        proposed = F((proposal*lattice).__floor__(), lattice)
        if not lo < proposed < hi:
            break
        value, choice = point(proposed)
        if F(value['theta']['hi']) < 1:
            lo, left, optimum = proposed, value, choice
        else:
            hi, right = proposed, value
    output = dict(status='FEASIBLE_IMPROVEMENTS_SCALAR_PENDING_COMPLETE_REVIEW',
        selected=left, epsilon=str(lo/71), bracket=dict(low=str(lo), high=str(hi)),
        index_optimum=optimum, history=history,
        author_adapter=case.further_provenance,
        chosen_background=case.further_background,
        new_root_restoration=case.further_root_restoration)
    if args.independent:
        checked, provenance, reviewer = independent(
            source, evidence, read(paths['upper']), lo, left['K'], bundle, parameter)
        comparison = reviewer.compare(checked, left)
        assert checked['closes']
        output.update(independent=checked, independent_adapter=provenance,
                      comparison=comparison)
        print('INDEPENDENT_PADIC_POINT', checked['theta']['hi'], flush=True)
    paths.update(search=Path(__file__), padic=Path(PADIC.__file__),
                 adapter=Path(BASE.__file__), design=PREVIOUS/'design.json')
    output['source_sha256'] = {str(p.relative_to(ROOT)):sha256(p.read_bytes()).hexdigest()
                               for p in paths.values()}
    output['seconds'] = time.monotonic()-started
    args.output.write_text(json.dumps(output, indent=2)+'\n')


if __name__ == '__main__':
    main()
