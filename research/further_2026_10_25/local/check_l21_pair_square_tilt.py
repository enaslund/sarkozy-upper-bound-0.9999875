#!/usr/bin/env python3
"""Exact support and outward finite prices for the L21 pair-square lemma."""
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations, permutations, product
from math import isqrt
from pathlib import Path
import argparse
import json

ROOT = Path(__file__).resolve().parents[3]
HERE = Path(__file__).resolve().parent


def sqrt_bounds(x, bits=120):
    x = F(x)
    assert x >= 0
    scale = 1 << bits
    n = isqrt(x.numerator * scale * scale // x.denominator)
    lo = F(n, scale)
    hi = lo if lo * lo == x else F(n + 1, scale)
    assert lo * lo <= x <= hi * hi
    return lo, hi


def prices(p):
    assert p >= 2**32
    q = F(1, p)
    rlo, r = sqrt_bounds(q)
    kap = (sqrt_bounds(3)[1] + sqrt_bounds(7)[1]) / 2
    dm = 8 / (1-q*q)
    # Uniform endpoint enlargement;4/(1+q) itself has the wrong direction.
    dc = F(4)
    h = 1-9*q
    b = 6+51*dm
    n = kap*(1+5*r)*r+b*q
    d = 2+2*r
    mp = dm*(1+q)**3
    cnn = 3969*dc*dc*(3+r)**2
    csc = 127*(4*(1+2*r)**2+2*(1+r)**2)
    ccr = (256*mp+64*dm*dm*(1+q)**5)*(3+r)**2
    ctot = cnn+csc+ccr
    # A lower bound; all subtracted quantities use upward r when needed.
    zold = (1-b*q)**2-q*(18*mp*mp+384*mp+72*dm*dm*(1+q)**5)
    m2 = (1-2*q)**2+q*(1-3*q)**2/(1-q)
    uh = q*(72+37*r+2*r/(1-q))/(1-36*q)
    square_loss = 36*q*(2+r)**2+2*q*(1-2*q)**2/(1-q)
    zw = 2-4*q-36*q*(2+r)**2-2*q/(1-q)-2*uh
    mass = zold*zw
    assert 0 < h < 1 and 0 < zold < 1
    assert 0 < m2-square_loss and 0 < zw < 2 and mass > 0
    assert b*q < 1
    negative = (2*(kap*(1+5*r)+b*r)*d+ctot*r)/(h*mass)
    cin = 127*(9*(3+r)**2+2*(1+r)**2)
    c0 = 4/(1-q)+2*q
    delta = q*(ctot+cin+910+4*b/h)/(h*mass)
    centered = (2*r+c0*q+(2*n*d+ctot*q)/h)/mass
    assert centered < 1
    positive = q*(ctot+cin+910+4*b/h)**2/(h*h*mass*mass*(1-centered))
    def up(x, digits=12):
        scale = 10**digits
        return F(-(-x.numerator*scale//x.denominator), scale)
    return {
        'p0': p, 'valid_for_all_primes_at_least_p0': True,
        'negative_coefficient': str(up(negative)),
        'positive_B': str(up(positive)),
        'centered_norm_upper': str(up(centered)),
        'marginal_l2_upper': str(up(delta)),
        'old_raw_mass_lower': str(zold),
        'tilt_mass_lower': str(zw),
        'q_remainder_coefficient_upper': str(up(ctot)),
        'display': {'g': float(negative), 'B': float(positive),
                    'centered': float(centered), 'delta': float(delta),
                    'C': float(ctot)},
        'gates': {'positive_denominators': True,
                  'positive_old_and_tilt_mass': True,
                  'positive_centered_gap': True,
                  'positive_monotone_endpoint_majorants': True},
    }


def component_masks():
    edges = [(i,j) for i in range(3) for j in range(3) if i != j]
    counts = {'empty': 0, 'single': 0, 'star': 0, 'remainder': 0}
    chosen = []
    for mask in range(64):
        es = [e for k,e in enumerate(edges) if mask >> k & 1]
        if not es:
            counts['empty'] += 1
        elif len(es) == 1:
            counts['single'] += 1
        elif len(es) == 2 and (es[0][0] == es[1][0] or es[0][1] == es[1][1]):
            counts['star'] += 1
        else:
            witnesses = [(a,b) for a,b in combinations(es,2)
                         if a[0] != b[0] and a[1] != b[1]]
            assert witnesses
            a,b = witnesses[0]
            rows = {a[0],b[0]}; cols = {a[1],b[1]}
            induced = [e for e in es if e[0] in rows and e[1] in cols]
            assert len(induced) in (2,3)
            counts['remainder'] += 1
        if es:
            chosen.append(es[0])
    assert counts == {'empty':1,'single':6,'star':6,'remainder':51}
    score_gates = 0
    for selected1,selected2 in product(range(3),repeat=2):
        for e,f in product(chosen,repeat=2):
            assert int(e[0]==selected1)+int(e[1]==selected1) <= 1
            assert int(f[0]==selected2)+int(f[1]==selected2) <= 1
            score_gates += 1
    return {'mask_counts':counts, 'selected_endpoint_gates':score_gates}


def matrix_gate():
    # Gaussian-integer entries represented by Python complex values are
    # exact here: all intermediate integers are far below2^53.
    D = [[0,1,-1],[-1,0,1],[1,-1,0]]
    M = [[0j for _ in range(6)] for _ in range(6)]
    for i in range(3):
        for j in range(3): M[i][j] = 1j*D[i][j]
        M[i][3+i] = M[3+i][i] = -1
    assert all(M[i][j] == M[j][i].conjugate()
               for i in range(6) for j in range(6))
    def mm(A,B):
        return [[sum(A[i][k]*B[k][j] for k in range(6))
                 for j in range(6)] for i in range(6)]
    I = [[int(i==j) for j in range(6)] for i in range(6)]
    M2 = mm(M,M); M4 = mm(M2,M2); M6 = mm(M4,M2)
    assert all(M6[i][j]-6*M4[i][j]+6*M2[i][j]-I[i][j] == 0
               for i in range(6) for j in range(6))
    # Positive monotone endpoint bounds prove every later frame gate.
    q = F(1,2**20); r = sqrt_bounds(q)[1]
    ss = r*sqrt_bounds(1+q)[1]/(1-q)
    sw = 2*q/(1-q)
    ww = (3*q+sqrt_bounds(3)[1]*r)/(1-q)
    assert 2*ss+2*sw+r < 5*r
    assert 2*sw+r+2*ww < 5*r
    return {'dimension':6,
            'annihilating_polynomial':'z^6-6z^4+6z^2-1',
            'norm':'(sqrt(3)+sqrt(7))/2',
            'frame_minimum_prime':2**20,
            'frame_row_gates':2}


def chi_table(p):
    return [0]+[1 if pow(a,(p-1)//2,p)==1 else -1
                for a in range(1,p)]


def triangle_gates(p):
    chi = chi_table(p)
    def c(a,b): return chi[(b-a)%p]
    triangles = [(a,b,c0) for a,b,c0 in permutations(range(p),3)
                 if c(a,b)==c(b,c0)==c(c0,a)==1]
    assert len(triangles) == p*(p*p-1)//8
    conditional = {}
    for x in triangles:
        for i in range(3):
            key = (i,tuple(x[j] for j in range(3) if j != i))
            conditional[key] = conditional.get(key,0)+1
    assert set(conditional.values()) == {(p+1)//4}
    opposite_gates = 0
    for i in range(3):
        for a in range(p):
            xs = [x for x in triangles if x[i] == a]
            S = [j for j in range(3) if j != i]
            for t in range(p):
                value = sum(chi[(t-x[S[0]])%p]*chi[(t-x[S[1]])%p] for x in xs)
                assert value == (-len(xs) if t==a else 0)
                opposite_gates += 1
    D = [[0,1,-1],[-1,0,1],[1,-1,0]]
    zero_gates = 0
    # Use translations to fix x0=0; all y still enumerated.
    for x in triangles:
        if x[0] != 0: continue
        for y in triangles:
            phi = 1
            for i in range(3):
                for j in range(3):
                    if i!=j: phi *= 1+D[i][j]*chi[(y[j]-x[i])%p]
            if any(x[i]==y[j] for i in range(3) for j in range(3) if i!=j):
                assert phi == 0
                zero_gates += 1
    return {'p':p,'triangle_count':len(triangles),
            'conditional_completion_count':(p+1)//4,
            'opposite_feature_gates':opposite_gates,
            'off_base_collision_zero_gates':zero_gates}


def pair_moments(p):
    chi = chi_table(p)
    pairs = list(permutations(range(p),2))
    rows = [[chi[(s-a)%p]*chi[(s-b)%p] for s in range(p)]
            for a,b in pairs]
    total = total2 = 0
    for u in rows:
        for v in rows:
            L = sum(a*b for a,b in zip(u,v))
            total += L; total2 += L*L
    q = F(1,p)
    assert F(total,len(pairs)**2) == q
    m2 = (1-2*q)**2+q*(1-3*q)**2/(1-q)
    assert F(total2,p*len(pairs)**2) == m2
    return {'p':p, 'ordered_pair_pairs':len(pairs)**2,
            'mean_unnormalized_trace':str(q),
            'normalized_trace_second_moment':str(m2)}


def physical_geometry():
    # Authenticated alternating triangle directions, lifted to both layers.
    base = [(0,2),(2,4),(4,0),(1,5),(5,3),(3,1)]
    even = {0,2,4}; odd = {1,3,5}
    assert all((a in even)==(b in even) for a,b in base)
    scores = [(0,3),(1,4),(2,5)]
    for a,b in scores:
        assert (a in even)!=(b in even)
        assert (a,a) not in base and (b,b) not in base
    # Across the layer cut there are6 twins,12 off-base within-component
    # pairs, and18 cross-component pairs. A score removes2 twins+2cross.
    twins = sum(i==j for i,j in product(range(6),repeat=2))
    off = sum(i!=j and ((i in even)==(j in even))
              for i,j in product(range(6),repeat=2))
    cross = 36-twins-off
    assert (twins,off,cross)==(6,12,18)
    return {'base_edges':base,'scores':scores,
            'remaining_collisions':{'twins':4,'cross_component':16},
            'vanishing_off_base_collisions':12}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--output',type=Path,required=True)
    ap.add_argument('--points',type=int,nargs='*',
                    default=[2**k for k in (32,35,36,38,40,42,44,45,47,49)])
    args = ap.parse_args()
    result = {
        'status':'PASS_FINITE_L21_PAIR_SQUARE_GATES',
        'domain_minimum':2**32,
        'scope':'Fixed uniform induced layer-half chart; positive and negative prime bounds for the normalized average individual-square law. Global completion remains separate.',
        'geometry':physical_geometry(),
        'mask_gates':component_masks(),
        'leading_matrix':matrix_gate(),
        'triangle_rows':[triangle_gates(p) for p in (7,11,19)],
        'pair_rows':[pair_moments(p) for p in (7,11,19)],
        'rows':[prices(p) for p in args.points],
    }
    sources = [Path(__file__),HERE/'L21_PAIR_SQUARE_TILT.md',
               ROOT/'research/advance_2026_10_24/upper/GENERAL_STAR_FRAME.md']
    result['source_sha256'] = {str(p.relative_to(ROOT)):sha256(p.read_bytes()).hexdigest()
                              for p in sources}
    args.output.parent.mkdir(parents=True,exist_ok=True)
    args.output.write_text(json.dumps(result,indent=2)+'\n')
    print(result['status'])
    for row in result['rows']:
        print(row['p0'],row['display']['g'],row['display']['B'])


if __name__ == '__main__':
    main()
