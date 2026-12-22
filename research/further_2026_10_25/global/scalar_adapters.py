#!/usr/bin/env python3
"""Explicit one-line adapters of the two independently assembled scalars.

The frozen providers are not edited. Each adapter verifies its exact
replacement site and retains the provider's remaining source verbatim.
The reviewer computes the new component prices independently.
"""
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
from types import MethodType
import importlib.util
import inspect
import sys
import textwrap

sys.dont_write_bytecode = True
if not __debug__:
    raise RuntimeError('Assertions are required.')
ROOT = Path(__file__).resolve().parents[3]
BASE = ROOT/'research/advance_2026_10_24'
AREA = Path(__file__).resolve().parents[1]


def module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    result = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(result)
    return result


E = module('further_frozen_evaluator', BASE/'global/evaluate_signed.py')
PRICE = module('further_chosen_background', AREA/'envelopes/chosen_background.py')


def adapted(function, old, new, extra):
    original = textwrap.dedent(inspect.getsource(function))
    assert original.count(old) == 1, 'The frozen substitution site changed.'
    replacement = original.replace(old, new)
    namespace = dict(function.__globals__, **extra)
    exec(compile(replacement, str(Path(__file__).resolve()), 'exec'), namespace)
    return namespace[function.__name__], dict(
        original_function_sha256=sha256(original.encode()).hexdigest(),
        old=old, new=new,
        scope='All other statements in this function are inherited verbatim.')


def make(source, evidence, upper_path, bundle, law_parameter):
    case = E.make(source, evidence, upper_path, bundle, F(law_parameter),
                  True, True, True, True)
    record = PRICE.price(source)
    case.invariant_background_price = F(record['invariant_price'])
    function, provenance = adapted(
        type(case).evaluate,
        'background=exp((U-S/4)/self.beta)',
        'background=exp(t*self.invariant_background_price)', {})
    case.evaluate = MethodType(function, case)
    case.further_provenance = provenance
    case.further_background = record
    return case


def independent_price(source):
    """Independent algebra: subtract the explicit noninvariant tags.

    The native formula supplies a shared assigned total and a nonnegative
    generic residual. We retain Eadd and H, with no residual assigned to
    the invariant category. This does not call the author's price API.
    """
    beta = F(source['advance_reference_bracket']['beta'])
    assert 1 <= beta <= 2
    invariant = generic = used = F(0)
    for piece in source['middle']['pieces']:
        local, X = piece['local'], int(piece['X'])
        vd, ws = map(F, (local['weights']['vD'], local['weights']['S']))
        moment = [F(v.get('exact_hi', v['hi'])) for v in piece['degree_charges']]
        pol = F(local['polarization_coefficient']['hi'])
        leading = 2*beta*vd*moment[0]
        cubic = (2*vd*pol+12*ws*X/(X-3))*moment[1]
        noninvariant = 2*(beta-1)*vd*moment[0]+2*vd*pol*moment[1]
        target = F(piece['charges']['U0'].get('exact_hi', piece['charges']['U0']['hi']))
        assert 0 <= noninvariant <= leading+cubic <= target
        assert F(local['U0_2']['lo']) <= 2*beta*vd <= F(local['U0_2']['hi'])
        assert 2*vd*pol+12*ws*X/(X-3) <= F(local['U0_3']['hi'])
        invariant += leading+cubic-noninvariant
        generic += noninvariant+target-leading-cubic
        used += target
    total = F(source['middle']['U0']['hi'])
    assert used <= total and invariant+generic == used
    assert 0 <= invariant <= total
    return invariant


def independent_check(source, evidence, upper, a, K, bundle, law_parameter):
    reviewer = module('further_frozen_independent', BASE/'envelopes/check_beta_scalar.py')
    function, provenance = adapted(
        reviewer.check,
        "bg=exp((middle['U0']-S/4)/beta)",
        'bg=exp(t*further_invariant_price(source))',
        {'further_invariant_price': independent_price})
    result = function(source, evidence, upper, F(a), int(K),
        law_parameter=F(law_parameter), bundle=bundle, root_variant='modular',
        background=(1, 2), mean_degree=4, higher=True, anchor=F(a),
        tail_pool=2**31, invariant_error=True, invariant_orbits=True,
        piece_product_caps=True)
    return result, provenance, reviewer
