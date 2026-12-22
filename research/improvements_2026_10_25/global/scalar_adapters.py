#!/usr/bin/env python3
"""Complete scalar assemblies for explicitly certified per-band root laws.

The restoration formulas are unchanged. The new manifest permits separately
proved parameters at earlier bands, instead of the previous selected pair of
parameters. Native construction and envelope proofs are independent gates.
"""
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
import importlib.util
import inspect
import sys
import textwrap

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
PREVIOUS = ROOT/'research/further_2026_10_25/global'
sys.path.insert(0, str(PREVIOUS))
spec = importlib.util.spec_from_file_location('improvements_base_scalar', PREVIOUS/'scalar_adapters.py')
BASE_ADAPTER = importlib.util.module_from_spec(spec)
spec.loader.exec_module(BASE_ADAPTER)
BASE, AREA, E, PRICE = (getattr(BASE_ADAPTER, k) for k in ('BASE', 'AREA', 'E', 'PRICE'))
independent_price = BASE_ADAPTER.independent_price


def up(value):
    value = F(value)
    return F(-((-value.numerator*10**30)//value.denominator), 10**30)


def authenticate(source):
    plan = source['further_root_construction']
    assert plan['changes'] and plan['parameter'] == 'per-band'
    for path, digest in plan['source_sha256'].items():
        assert sha256((ROOT/path).read_bytes()).hexdigest() == digest, path
    choices = {int(v['X']):v for v in plan['changes']}
    assert len(choices) == len(plan['changes'])
    for piece in source['middle']['pieces']:
        law = piece['local'].get('further_root_law')
        if law is None:
            assert int(piece['X']) not in choices
            continue
        chosen = choices[int(piece['X'])]
        assert law['family'] in ('average_three_pair_squares', 'square_of_average_pair_scores', 'coherent_39_square')
        assert all(law[k] == chosen[k] for k in
                   ('family', 'parameter', 'single_ratio', 'single_variance'))
        t = F(law['parameter'])
        if law['family'] == 'coherent_39_square':
            assert 0 < t <= F(12, 5) and F(law['positive_floor']) == F(1, 100)
            extension = source['improvements_native_construction']['coherent39_extension']
            assert t == F(extension.get('parameter', '12/5'))
            assert int(piece['X']) in extension['bands'] and int(piece['X']) >= 2**40
            assert chosen['positive_floor'] == law['positive_floor']
        else:
            assert 0 < t and t*t <= 3
            if law['family'] == 'average_three_pair_squares':
                assert t <= 1
        assert law['fixed_induced_halves']
        assert int(law['minimum_prime']) == int(piece['X'])
        assert piece['local']['weights'] == chosen['new_weights']
        assert F(law['single_ratio']) >= 1 and F(law['single_variance']) >= 0
    return choices


def make(source, evidence, upper_path, bundle, law_parameter):
    choices = authenticate(source)
    case = BASE_ADAPTER.make(source, evidence, upper_path, bundle, law_parameter)
    records = []
    for row, primitive in zip(case.rows, case.pieces['rows']):
        if row['X'] not in choices:
            continue
        selected = choices[row['X']]
        count = int(row['count'])
        before = {key:str(row[key]) for key in ('M', 'chi')}
        row['M'] = up(F(selected['single_ratio'])**count)
        row['chi'] = up((1+F(selected['single_variance']))**count-1)
        primitive.update(M=str(row['M']), chi=str(row['chi']))
        records.append(dict(X=row['X'], count=count, before=before,
                            after={key:str(row[key]) for key in ('M', 'chi')}))
    assert len(records) == len(choices)
    case.further_root_restoration = records
    return case


def independent_check(source, evidence, upper, a, K, bundle, law_parameter):
    authenticate(source)
    reviewer = BASE_ADAPTER.module('improvements_independent', BASE/'envelopes/check_beta_scalar.py')
    original_inputs = reviewer.piece_inputs
    def independent_inputs(source, evidence, variant):
        result = original_inputs(source, evidence, variant)
        for piece, row in zip(source['middle']['pieces'], result['rows']):
            assert int(piece['X']) == int(row['X'])
            law = piece['local'].get('further_root_law')
            if not law:
                continue
            count = int(row['count'])
            for key, value in (
                ('M', F(law['single_ratio'])**count),
                ('chi', (1+F(law['single_variance']))**count-1)):
                num = value.numerator*10**30
                row[key] = str(F((num+value.denominator-1)//value.denominator, 10**30))
        return result
    original = textwrap.dedent(inspect.getsource(reviewer.check))
    old = "bg=exp((middle['U0']-S/4)/beta)"
    new = 'bg=exp(t*further_invariant_price(source))'
    assert original.count(old) == 1
    namespace = dict(reviewer.check.__globals__, piece_inputs=independent_inputs,
                     further_invariant_price=independent_price)
    exec(compile(original.replace(old, new), str(Path(__file__).resolve()), 'exec'), namespace)
    result = namespace['check'](source, evidence, upper, F(a), int(K),
        law_parameter=F(law_parameter), bundle=bundle, root_variant='modular',
        background=(1, 2), mean_degree=4, higher=True, anchor=F(a), tail_pool=2**31,
        invariant_error=True, invariant_orbits=True, piece_product_caps=True)
    provenance = dict(original_function_sha256=sha256(original.encode()).hexdigest(),
        old=old, new=new,
        additional_primitive='Independent tensor range and second moment from explicit new-root inputs.')
    return result, provenance, reviewer
