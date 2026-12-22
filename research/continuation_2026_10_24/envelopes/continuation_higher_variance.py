#!/usr/bin/env python3
"""Additional degree-three/four variance, disjoint from the pair ledger.

Pure skew quartics retain the SAME raw envelope coefficient as their cost.
Other degree-three/four even-parity terms use the full norm interface.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import factorial
from pathlib import Path
import json
import sys
sys.dont_write_bytecode=True
from restoration import I,ROOT,legacy_adapter


def positive_even_mixed(selected,symmetric,skew):
    """Even skew parity, with at least one symmetric factor."""
    total=I(0)
    for mask in product((False,True),repeat=len(selected)):
        if sum(mask)%2 or all(mask):continue
        value=I(1)
        for i,is_skew in zip(selected,mask):
            value*=skew[i] if is_skew else symmetric[i]
        total+=value
    return total


def coupon(system,sf,se,gf,ge,bf,be,kff4,kee4=None):
    """All input prices are aggregate chosen piece caps over two embeddings."""
    assert len(sf)==len(se)==len(gf)==len(ge)==len(bf)==len(be)==len(system.rows)
    mixedF=mixedE=pureF=pureE=I(0)
    by_degree={3:I(0),4:I(0)}
    largest_gain=I(0)
    for selected in system.multisets((3,4)):
        k=len(selected)
        gainF=system.gain(selected,'F')
        gainE=system.gain(selected,'E',aligned=True)
        assert gainF.hi<1 and gainE.hi<1
        largest_gain=I(max(largest_gain.lo,gainF.lo,gainE.lo),
                       max(largest_gain.hi,gainF.hi,gainE.hi))
        denominator=2**(k-1)
        for count in Counter(selected).values():denominator*=factorial(count)
        termF=gainF*positive_even_mixed(selected,sf,gf)/denominator
        termE=gainE*positive_even_mixed(selected,se,ge)/denominator
        mixedF+=termF
        mixedE+=termE
        by_degree[k]+=termF+termE
        if k==4:
            fprod=eprod=I(1)
            for i in selected:
                fprod*=bf[i];eprod*=be[i]
            termF=F(kff4)*gainF*fprod/denominator
            pureF+=termF
            by_degree[k]+=termF
            if kee4 is not None:
                termE=F(kee4)*gainE*eprod/denominator
                pureE+=termE
                by_degree[k]+=termE
    return dict(mixed_F=mixedF,mixed_E=mixedE,pure_F4=pureF,pure_E4=pureE,
                total=mixedF+mixedE+pureF+pureE,maximum_gain=largest_gain,
                by_degree=by_degree)


def compute(a=F(243319543,312500000000)):
    # Raw prices require their explicit leading/arm proof. This example
    # simply reproduces the current continuation ledgers on the old pieces.
    sys.path.insert(0,str(Path(__file__).parents[1]/'local'))
    from raw_prices import raw_ledgers
    from weighted_frames import compute as envelopes
    source=json.loads((ROOT/'research/roadmap_2026_10_18/item12/generated_c9800_b49_source.json').read_text())
    raw=raw_ledgers(source)
    system,t=legacy_adapter(a)
    env=envelopes(39903170)
    kff4=next(F(row['kappa']) for row in env['general'] if (row['n'],row['m'])==(4,0))
    kee4=next(F(row['kappa']) for row in env['even_matching'] if row['m']==4)
    prices=lambda key:[t*F(row['prices'][key]) for row in raw['rows']]
    values=coupon(system,prices('SF'),prices('SE'),prices('GF'),prices('GE'),
                  prices('BF'),prices('BE'),kff4,kee4)
    return dict(status='PASS_HIGHER_ALIGNED_VARIANCE',a=str(a),
                kappa_F4=str(kff4),kappa_E4=str(kee4),
                values={k:({str(d):v.record()for d,v in value.items()}
                           if isinstance(value,dict)else value.record())
                        for k,value in values.items()},
                theta_saving=(F(63,64)*values['total']).record())


if __name__=='__main__':
    result=compute()
    Path(__file__).with_suffix('.json').write_text(json.dumps(result,indent=2)+'\n')
    print(result['status'])
    print('theta saving',result['theta_saving'])
