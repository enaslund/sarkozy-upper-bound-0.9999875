#!/usr/bin/env python3
"""Retain mutually exclusive pinned cyclic orientations in L20 collisions."""
from fractions import Fraction as F
from pathlib import Path
from math import ceil
import argparse,hashlib,json,sys
sys.dont_write_bytecode=True
import l20_collision_zero as Z
L=Z.L;HERE=Path(__file__).resolve().parent
COEFFICIENTS=(0,96,3712,81920,1245184,12582912,67108864)


def bound(p):
    assert p>=2**20
    L._l20();I=L.J;q=F(1,p);r=1/I.of(p).sqrt()
    e2=r+48*q;e3=5*r+96*q;e4=17*r+192*q
    denominator=(1-r-24*q)**4*(1-6*q)**2
    assert denominator.lo>0 and e4.lt(1)
    U=(1+e4)**6
    single=32*q*(1+e3)**2*(1+e4)**3+64*q*(1+e2)*(1+e3)**2*(1+e4)**2
    multiple=sum((I.of(c)*q**k for k,c in enumerate(COEFFICIENTS)if k>=2),I.of(0))
    raw=(single+U*multiple)/denominator
    assert raw.lt(Z.bound(p)['raw'])
    return dict(raw=raw,coefficient_over_q=raw/q,single=single/denominator,
                multiple=U*multiple/denominator,density_numerator=U,
                density_denominator=denominator,subset_coefficients=list(COEFFICIENTS),
                core_single_coefficient=32,pair_single_coefficient=64,
                leading_coefficient=96)


def certify(p):
    L._l20();base=L.base;I=L.J
    old=base.retained.components('L20',p);rect=L.gap_bound(p);fresh=bound(p)
    q=F(1,p);r=rect['compressed_frame']['r'];theta=(1-q)*(1-3*q)*(1-7*q)
    M5=(1-q)*(q*q+2*q*r)
    mean=4*(M5+8*q*q+33*q**3+25*q**4)/theta
    epsZ=old['nonstar']+fresh['raw']+mean;assert epsZ.lt(F(1,2))
    RZ=1/(1-epsZ)
    C=RZ*(rect['raw_negative_and_nontrivial_norm']+fresh['raw'])
    H=RZ*(old['nonstar']+fresh['raw']);chi=base.V.root_chi(p)
    assert C.lt(1)and H.lt(1)
    g_interval=C/r;g=F(ceil(F(g_interval.hi)*10**12),10**12)
    positive=p*chi/(1-H)
    return dict(prime_class=3,p0=p,clean_g=g,positive_B=positive,
                rectangular=rect,raw_centered=C,invariant_centered_bound=H,
                constant_coupling_squared=chi,g_interval=g_interval,
                retained_nonstar=old['nonstar'],collision=fresh['raw'],collision_details=fresh,
                epsZ=epsZ,RZ=RZ,variant='cyclic_balanced_pinned_collisions_and_pair_gap',
                tests=[dict(zero_cross_pairs=16,mutually_exclusive_core_orientations=True,
                            exact_subset_completion=True,ordered_single_collision=True,
                            actual_domain_minimum=2**20)])


if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('--output',type=Path,required=True)
    parser.add_argument('--points',type=int,nargs='*');args=parser.parse_args()
    historical=L.initialize()
    points=args.points or [int(r['p0'])for r in json.loads((HERE/'low_domain.json').read_text())['rows']]
    rows=[]
    for p in points:
        row=certify(p);rows.append(row)
        print(p,float(row['clean_g']),float(row['collision_details']['coefficient_over_q'].hi),flush=True)
    result=dict(status='PASS_LOW_DOMAIN_LOCAL_AND_L20_GATES',variant='balanced_cyclic_collisions_96',domain_minimum=2**20,
                rows=L.base.V.B.to_jsonable(rows),native_grid_sha256=L.base.V.sha(historical))
    paths=(Path(__file__),HERE/'l20_collision_zero.py',HERE/'low_domain.py',HERE/'L20_COLLISION_BALANCED.md')
    result['source_sha256']={str(p.relative_to(L.ROOT)):hashlib.sha256(p.read_bytes()).hexdigest()for p in paths if p.exists()}
    args.output.write_text(json.dumps(result,indent=2)+'\n')
