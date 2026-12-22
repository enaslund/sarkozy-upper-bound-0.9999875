#!/usr/bin/env python3
"""Recover selected variance with positive, disjoint physical backgrounds."""
from fractions import Fraction as F
from pathlib import Path
import argparse
import hashlib
import json
import sys
sys.dont_write_bytecode = True
from restoration import I, ROOT, legacy_adapter


def gain_tables(system, background_degrees=(1,2)):
    """No prices are built into these lower gains.

    Matching gains use two aligned corners, on the whole selected and
    background set. This also supplies the one-block aggregate E gain.
    """
    tables = {'F':{},'E':{}}
    for selected in system.multisets((1,2)):
        for family in tables:
            gain = system.gain(selected,family,background_degrees,
                               aligned=(family=='E'))
            assert 0 <= gain.lo <= gain.hi < 1
            tables[family][selected] = gain
    return tables


def price_tables(tables, sf, se, bf, ae, kff, kee=F('.707108')):
    """Complete variance credit with homogeneous raw F arm prices.

    bf may instead be full F prices if kff includes the matching Z^2.
    Whichever convention is used must also be used in the FF cost.
    Every list is a chosen upper-price list, not an actual norm estimate.
    """
    assert len(sf)==len(se)==len(bf)==len(ae)
    lf = sum((tables['F'][i,]*sf[i] for i in range(len(sf))),I(0))
    le = sum((tables['E'][i,]*se[i] for i in range(len(sf))),I(0))
    ssf=sse=ff=ee=I(0)
    for i in range(len(sf)):
        for j in range(len(sf)):
            selected=tuple(sorted((i,j)))
            gf,ge=tables['F'][selected],tables['E'][selected]
            ssf+=gf*sf[i]*sf[j]/4
            sse+=ge*se[i]*se[j]/4
            ff+=I(kff)*gf*bf[i]*bf[j]/4
            ee+=I(kee)*ge*ae[i]*ae[j]/4
    return dict(linear_F=lf,linear_E=le,symmetric_F=ssf,symmetric_E=sse,
                skew_F=ff,skew_E=ee,total=lf+le+ssf+sse+ff+ee)


def compute(a=F(243319543,312500000000), background_degrees=(1,2)):
    system,t=legacy_adapter(a)
    new=gain_tables(system,background_degrees)
    old=gain_tables(system,())
    # Use the already verified positive FF cap from the frozen recipe.
    selected=json.loads((ROOT/'research/push_2026_10_24/further_search/final_search.json').read_text())
    assert selected['status']=='PASS_FURTHER_FRESH_ASSIGNED_SCALAR'
    kff=F(next(row for row in selected['parameters']['general']
               if (row['n'],row['m'])==(2,0))['kappa'])
    rs,ra=F('.0056001808'),F('1.4575630174')
    sf=[t*rs*r['sf'] for r in system.rows]
    se=[t*r['se'] for r in system.rows]
    bf=[t*ra*r['f'] for r in system.rows]
    ae=[t*r['e'] for r in system.rows]
    newpriced=price_tables(new,sf,se,bf,ae,kff)
    oldpriced=price_tables(old,sf,se,bf,ae,kff)
    delta=newpriced['total']-oldpriced['total']
    return dict(status='PASS_POSITIVE_BACKGROUND_VARIANCE',a=str(a),
                background_degrees=list(background_degrees),
                kff=str(kff),
                baseline={k:v.record() for k,v in oldpriced.items()},
                improved={k:v.record() for k,v in newpriced.items()},
                delta_D=delta.record(),theta_saving=(F(63,64)*delta).record(),
                gains={family:{','.join(map(str,m)):g.record() for m,g in vals.items()}
                       for family,vals in new.items()},
                source_sha256={str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest()
                    for p in (Path(__file__),Path(__file__).with_name('restoration.py'),
                     ROOT/'research/push_2026_10_24/further_search/final_search.json',
                     ROOT/'paper/sections/record_2026_10_18/variance_linear.tex',
                     ROOT/'paper/sections/record_2026_10_18/positive_means.tex')})


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--a',default='243319543/312500000000')
    args=parser.parse_args()
    result=compute(F(args.a))
    Path(__file__).with_suffix('.json').write_text(json.dumps(result,indent=2)+'\n')
    print(result['status'])
    print('theta saving',result['theta_saving'])
