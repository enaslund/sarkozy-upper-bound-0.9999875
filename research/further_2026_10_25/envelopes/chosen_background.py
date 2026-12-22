#!/usr/bin/env python3
"""Exact chosen invariant-addition price for the existing beta reference.

This reconstructs the positive M=mu+Eadd+H price from the same local
coefficients and exact degree charges used for U. It does not interpret
an upper norm estimate as a lower bound for an actual operator.
"""
from fractions import Fraction as F
from hashlib import sha256
from math import factorial
from pathlib import Path
import argparse
import json
import sys
sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT/'research/handoff_2026_10_23/tools'))
from conditional_scalars import I, exp


def upper(record):
    return F(record.get('exact_hi', record['hi']))


def price(source):
    beta = F(source['advance_reference_bracket']['beta'])
    assert 1 <= beta <= 2
    rows = []
    invariant = noninvariant = total = F(0)
    for piece in source['middle']['pieces']:
        X = int(piece['X'])
        loc = piece['local']
        weights = {k:F(v) for k,v in loc['weights'].items()}
        i2, i3 = [upper(v) for v in piece['degree_charges'][:2]]
        vD, wS = weights['vD'], weights['S']
        polar = F(loc['polarization_coefficient']['hi'])
        eadd = 2*vD*i2
        h = 12*wS/(1-F(3,X))*i3
        g = 2*vD*polar*i3
        common_f = (beta-1)*eadd
        u = upper(piece['charges']['U0'])
        assert F(loc['U0_2']['lo']) <= 2*beta*vD <= F(loc['U0_2']['hi'])
        assert 0 <= eadd+h+g+common_f <= u
        assert F(loc['U0_3']['hi']) >= 2*vD*polar+12*wS/(1-F(3,X))
        invariant += eadd+h
        noninvariant += g+common_f
        total += u
        rows.append(dict(X=X, invariant=str(eadd+h), Eadd=str(eadd),
                         H=str(h), G=str(g), common_F=str(common_f),
                         chosen_U=str(u), unused_price=str(u-eadd-h-g-common_f)))
    U = F(source['middle']['U0']['hi'])
    assert total <= U
    assert 0 <= invariant <= U
    return dict(status='PASS_EXACT_CHOSEN_INVARIANT_ADDITION_PRICE',
                beta=str(beta), source_a=source['a'],
                invariant_price=str(invariant),
                noninvariant_price=str(noninvariant),
                chosen_U=str(U), unused_price=str(U-invariant-noninvariant),
                rows=rows,
                scope='Chosen positive completed-series prices at the source a. Multiply every price by the same certified global transport factor.')


def impact(source, author, bundle):
    """Exact interval substitution at the archived a; no new-a search."""
    record = price(source)
    a, a0 = F(author['a']), F(source['a'])
    assert a >= a0
    budget = F(source['exact_log_budget_middle']['actual_partition_budget'])
    t = exp(2*(a-a0)*budget)
    interval = lambda row:I(row['lo'],row['hi'])
    U, S = [interval(author['ledger'][k]) for k in ('U','S')]
    old = exp((U-S/4)/F(record['beta']))
    new = exp(t*F(record['invariant_price']))
    change = new-old
    assert change.lo > 0
    BF, BE = [interval(author['raw_totals'][k]) for k in ('BF','BE')]
    error = author['invariant_error']
    unit = t*F(error['price']['one_delta_price_saving'])
    rows = []
    for name,row in bundle['general'].items():
        if int(row['n']):
            n,m = int(row['n']),int(row['m'])
            rows.append((f'{n},{m}',n,m,F(1,factorial(n)*factorial(m)),row))
    rows.extend((('2,0',2,0,F(1,2),bundle['pairs']['FF']),
                 ('1,1',1,1,F(1),bundle['pairs']['FE'])))
    for name,row in bundle['E_only'].items():
        if name in ('cross','aligned'):
            rows.append(('EE_'+name,0,2,F(1,4),row))
        else:
            m=int(row['m']); rows.append((f'0,{m}',0,m,F(1,factorial(m)),row))
    gains = {}
    for label,n,m,coefficient,row in rows:
        assert label in author['discounts'], label
        k, b = F(row['kappa']),F(row.get('invariant_kappa',row['kappa']))
        assert 0 <= b <= k
        mass = F(error['orbit_masses'][label]['one_delta_invariant_mass'])
        gain = change*(k-b+mass*unit)*BF**n*BE**m*coefficient
        gains[label] = gain
    saving = sum(gains.values(),I(0))
    theta = interval(author['theta'])-F(63,64)*saving
    return dict(status='PASS_FIXED_RECIPE_EXACT_BACKGROUND_SUBSTITUTION',
                a=str(a), old_background=old.record(), new_background=new.record(),
                uniform_discount_gain=saving.record(),
                theta=theta.record(), by_class={k:v.record() for k,v in gains.items()},
                chosen_price=record,
                scope='Only the invariant background exponent changes. All envelope witnesses, full-norm costs, restoration, mean, matching and index terms retain their archived values.')


if __name__ == '__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--source',type=Path,required=True)
    parser.add_argument('--author',type=Path)
    parser.add_argument('--envelopes',type=Path)
    parser.add_argument('--output',type=Path,required=True)
    args=parser.parse_args()
    source=json.loads(args.source.read_text())
    if args.author:
        assert args.envelopes
        result=impact(source,json.loads(args.author.read_text()),json.loads(args.envelopes.read_text()))
    else:result=price(source)
    inputs=[Path(__file__),Path(__file__).with_suffix('.md'),args.source]
    inputs.extend(p for p in (args.author,args.envelopes) if p)
    result['source_sha256']={(str(p.resolve().relative_to(ROOT)) if p.resolve().is_relative_to(ROOT)
                             else str(p.resolve())):sha256(p.read_bytes()).hexdigest() for p in inputs}
    args.output.write_text(json.dumps(result,indent=2)+'\n')
    print(result['status'])
    if args.author:print(result['theta'])
