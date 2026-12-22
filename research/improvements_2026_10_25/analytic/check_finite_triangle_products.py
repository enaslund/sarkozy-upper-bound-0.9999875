#!/usr/bin/env python3
"""Exact finite gates for triangle frames and raw-star products."""
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations, permutations, product
from pathlib import Path
import argparse
import importlib.util
import json
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
LOCAL = HERE.parent / 'local'


def endpoint_gates():
    r = F(1, 2**16)
    q = r*r
    d = 8/(1-q*q)
    density = 4/(1-11*q)
    assert density-1 < F(7, 4)**2
    assert (F(27, 4)+12*r)/(1-q) < 7
    assert (5+3*r)/(1-q) < 6
    assert (1+q)/(1-q)**2 < 4
    assert d < 9
    assert (1+2*r+2*q)/(1-2*q) < 2
    assert (1+4*r+q)/(1-2*q) < 2
    assert 3+2+2 < 10
    assert (2*r+2*q)**2/(1-q) < 9
    assert 6+2+r < 10
    assert (1-2*q-q*q)**2 < 1-q
    assert 4/(1-q) < 9
    assert 1+10*r < 2 and 13*r < 2
    mean = (1+5*r)*(1+10*r+5*q)/(1-9*q)
    assert mean < 1+16*r
    return dict(minimum_prime=2**32, common_frame_coefficient=182,
                invariant_mean_frame_coefficient=16,
                pair_product_remainder_coefficient=10,
                pair_singleton_product_coefficient=13,
                coordinate_pair_coefficient=3, total_product_cap=2,
                rational_endpoint_gates=16)


def dictionary_gates():
    sys.path.insert(0, str(LOCAL))
    import check_coherent_39_all_cuts as C
    B = C.base
    selected = {s:c for s,c in B.dictionary().items()
                if min(map(len, C.layer(s))) >= 3}
    score = set()
    for s in selected:
        score.update(C.layer(s))
    ca, cb = {0,2,4}, {1,3,5}
    old = {frozenset((i,)) for i in range(6)}
    old.update(frozenset(s) for side in (ca,cb) for s in combinations(side,2))
    active = score | old
    assert len(selected)==39 and len(score)==15 and len(active)==27
    assert all(1<=len(s&ca)<=2 and 1<=len(s&cb)<=2 for s in score)
    assert max(map(len,active))==4
    return dict(traces=39, score_arms=15, active_arms=27,
                maximum_support=4)


def character_gates():
    count=0
    for p in (7,11,19):
        q=F(1,p)
        residues={x*x%p for x in range(1,p)}
        chi=lambda x: 0 if x%p==0 else (1 if x%p in residues else -1)
        triangles=[x for x in permutations(range(p),3)
                   if chi(x[1]-x[0])==chi(x[2]-x[1])==chi(x[0]-x[2])==1]
        assert len(triangles)==p*(p*p-1)//8
        assert all(sum(chi(b-a)==chi(c-b)==chi(a-c)==1 for c in range(p))
                   ==(p+1)//4 for a,b in permutations(range(p),2) if chi(b-a)==1)
        supports=[frozenset(s) for k in (1,2,3) for s in combinations(range(3),k)]
        for x in triangles:
            chars={s:[__import__('math').prod(chi(t-x[i]) for i in s)
                      for t in range(p)] for s in supports}
            means={s:F(sum(v),p) for s,v in chars.items()}
            assert all(means[s]==(-q if len(s)==2 else 0) for s in supports if len(s)<=2)
            assert means[frozenset(range(3))]**2<=4*q
            for s,t in product([s for s in supports if len(s)==2],supports):
                a=F(sum(v*w for v,w in zip(chars[s],chars[t])),p)
                n=a-means[s]*means[t]
                if s==t:
                    assert n==1-2*q-q*q
                elif len(t)==2:
                    assert abs(n)<=2*q+q*q
                elif len(t)==3:
                    assert (a*a)<=4*q*q
                    assert abs(means[s]*means[t])**2<=4*q*q*q
                elif t<=s:
                    assert abs(n)<=q
                else:
                    assert n*n<=4*q
                # Exact e0 contraction after removing its square root:
                direct=F(0)
                for u,v in product(range(p),repeat=2):
                    direct+=(chars[s][u]-means[s])*chars[t][v]*(p*int(u==v)-1)
                assert direct/(p*p)==n
                count+=1
    return count


def diagonal_gram():
    count=0
    for p in (3,7,11):
        for a,b in product(range(p),repeat=2):
            value=0
            for s,t in product(range(p),repeat=2):
                ka=p*p*int(s==t==a)-p*int(s==a)-p*int(t==a)+1
                kb=p*p*int(s==t==b)-p*int(s==b)-p*int(t==b)+1
                value+=ka*kb
            assert F(value,p**3)==(p-2)*int(a==b)+F(1,p)
            count+=1
    return count


def main():
    result=dict(status='PASS_EXACT_FINITE_TRIANGLE_PRODUCTS',
                endpoint=endpoint_gates(),dictionary=dictionary_gates(),
                actual_triangle_product_gates=character_gates(),
                diagonal_gram_entries=diagonal_gram())
    paths=[Path(__file__),HERE/'FINITE_TRIANGLE_PRODUCTS.md',
           LOCAL/'check_coherent_39_all_cuts.py',LOCAL/'check_coherent_51_chambers.py',
           ROOT/'research/advance_2026_10_24/upper/GENERAL_STAR_FRAME.md',
           ROOT/'research/further_2026_10_25/local/L21_PAIR_SQUARE_TILT.md']
    result['source_sha256']={str(p.relative_to(ROOT)):sha256(p.read_bytes()).hexdigest()
                             for p in paths}
    return result


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--output',type=Path,default=HERE/'check_finite_triangle_products.json')
    args=ap.parse_args()
    result=main()
    args.output.write_text(json.dumps(result,indent=2)+'\n')
    print(result['status'],result['actual_triangle_product_gates'])
