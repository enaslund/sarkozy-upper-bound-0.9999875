#!/usr/bin/env python3
"""Chosen E diagonals: additional mean coupons with unchanged matching cap.

The extra comparison-error exponent is included. Physical q coefficients
are chosen explicitly; they are never inferred as lower actual norm bounds.
"""
from collections import Counter
from fractions import Fraction as F
from math import prod
from pathlib import Path
import argparse
import hashlib
import json
import sys
sys.dont_write_bytecode = True
from restoration import I, ROOT, exp, maximum, legacy_adapter
from baseline import hi


def chosen_q(rows):
    source = json.loads((ROOT/'research/roadmap_2026_10_18/item12/generated_c9800_b49_source.json').read_text())
    coefficients = []
    total = F(0)
    for row,piece in zip(rows,source['middle']['pieces']):
        assert row['X'] == piece['X']
        loc = piece['local']
        q = F(loc['weights']['S'])*(hi(loc['E']['symmetric_coefficient'])+
                                   hi(loc['E']['skew_coefficient']))
        assert 2*q*row['i2'] <= row['e']+row['se']
        coefficients.append(q)
        total += row['e']+row['se']
    return coefficients,total


def coupon(system, q, max_degree=4, sharp_corners=True):
    """Only monomials with at least one chosen Q factor are retained."""
    assert len(q) == len(system.rows) and all(x >= 0 for x in q)
    d = system.ce
    totals = {}
    counts = {}
    for degree in range(1,max_degree+1):
        total = I(0)
        positive = 0
        for selected in system.multisets((degree,)):
            # Expand the positive polynomial of all labelings containing Q.
            # `empty` is the all-E_add coefficient, `nonempty` the rest.
            empty,nonempty = F(1),F(0)
            for i in selected:
                nonempty = nonempty*(d[i]+q[i])+empty*q[i]
                empty *= d[i]
            weight = system.choice_weight((),selected,[F(1)]*len(d))*nonempty
            joint = system.data(selected)
            lossfactor = 1 if sharp_corners else 2**(degree-1)
            restored = 2*maximum(0,joint['ell']-lossfactor*joint['C']*joint['eta'])
            if restored.lo > 0:
                positive += 1
            total += weight*restored
        totals[degree] = total
        counts[degree] = positive
    return sum(totals.values(),I(0)),totals,counts


def compute(a=F(243319543,312500000000), max_degree=4):
    system,t = legacy_adapter(a)
    q,T0 = chosen_q(system.rows)
    total,by_degree,counts = coupon(system,q,max_degree)
    Tqe = t*T0
    # This is the complete current matched Gram augmentation cap.
    Tk = t*(F('.0287742815')+F('.129121266500110226'))
    old_error = system.R*exp(Tk)
    new_error = system.R*exp(Tk+Tqe)
    sources = (Path(__file__),Path(__file__).with_name('restoration.py'),
               ROOT/'paper/sections/record_2026_10_18/direct_gram.tex',
               ROOT/'paper/sections/record_2026_10_18/positive_means.tex',
               ROOT/'paper/sections/record_2026_10_18/variance_higher.tex',
               ROOT/'research/roadmap_2026_10_18/item12/generated_c9800_b49_source.json')
    return dict(status='PASS_CHOSEN_MATCHING_MEAN_COUPON',a=str(a),
                maximum_degree=max_degree,corner_error_factor=1,
                physical_q=[str(x) for x in q],
                chosen_diagonal_price_cap=Tqe.record(),
                coupon=total.record(),
                by_degree={str(k):x.record() for k,x in by_degree.items()},
                positive_multisets=counts,
                old_error=old_error.record(),new_error=new_error.record(),
                delta_mean=(total-(new_error-old_error)).record(),
                theta_saving=((total-(new_error-old_error))/64).record(),
                source_sha256={str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest()
                               for p in sources})


if __name__ == '__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--degree',type=int,default=4)
    parser.add_argument('--a',default='243319543/312500000000')
    args=parser.parse_args()
    result=compute(F(args.a),args.degree)
    target=Path(__file__).with_name(f'matching_mean_degree{args.degree}.json')
    target.write_text(json.dumps(result,indent=2)+'\n')
    print(result['status'])
    print('coupon',result['coupon'])
    print('theta saving',result['theta_saving'])
