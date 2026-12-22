#!/usr/bin/env python3
"""Explicit positive-envelope providers on the audited Q >= 2^20 domain.

The advance signed arrays use the new actual-feature provider below the
frozen cutoff.  The unchanged E-only arrays are reconstructed here from
their masks and physical permutations, rather than calling a function
whose historical displayed-number assertions impose a higher cutoff.
No frozen module's globals or domain assertions are modified.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import permutations,product
from pathlib import Path
import hashlib
import sys
sys.dont_write_bytecode=True
ROOT=Path(__file__).resolve().parents[3]
AREA=ROOT/'research/advance_2026_10_24'
FROZEN=ROOT/'research/continuation_2026_10_24'
sys.path[:0]=[str(AREA/'local'),str(FROZEN/'envelopes'),str(FROZEN/'local')]
from actual_features import feature_bounds as historical_features
from weighted_frames import compute as historical_table,cap
from low_domain import feature_bounds as low_features
from raw_envelopes import load,FROZEN as PUSH

MINIMUM=2**20


@lru_cache(maxsize=64)
def feature_bounds(Q):
    assert int(Q)==Q and Q>=MINIMUM
    Q=int(Q)
    return historical_features(Q)if Q>=2**24 else low_features(Q)


def e_pair_rows(Q,feature):
    """Exact complementary masks, common reflection and full S3 average."""
    x=F('.707107');gamma=F(feature['Gamma_E'])
    assert gamma==1+F(1,Q-1)
    masks={
        'aligned':{(0,0):x,(0,1):F(1),(1,0):F(1),(1,1):2*x},
        'cross':{(0,0):F(1),(0,1):x,(1,0):2*x,(1,1):F(1)}}
    s0=(0,2,1);s1=(2,1,0);cycle=(1,2,0);inverse=(2,0,1)
    rows={}
    for name,weights in masks.items():
        assert all(weights[i,j]*weights[1-i,1-j]>=1
                   for i,j in product(range(2),repeat=2))
        first={v:F(0)for v in product(range(3),repeat=2)}
        full=dict(first)
        for (i,j),w in weights.items():
            first[i,j]+=w/2
            first[s0[i],(s0 if name=='aligned'else s1)[j]]+=w/2
            for sigma in permutations(range(3)):
                col=sigma[j]if name=='aligned'else cycle[sigma[inverse[j]]]
                full[sigma[i],col]+=w/6
        assert max(first.values())==x
        for (i,j),value in full.items():
            expected=(x if i==j else F(1,3))if name=='aligned'else(
                x/3 if j==cycle[i]else(1+x)/3)
            assert value==expected
        mass=4*sum(weights.values(),F(0))
        assert mass==F('16.485284')
        first_values=list(first.values());full_values=list(full.values())
        kh0=gamma**2*max(first_values);kb0=gamma**2*max(full_values)
        kh=min(kh0,cap(first_values,0,2,feature))
        kb=min(kb0,cap(full_values,0,2,feature))
        assert 0<kb<=kh
        rows[name]=dict(kappa=str(kh),invariant_kappa=str(kb),mass=str(mass),
            unweighted_kappa=str(kh0),unweighted_invariant_kappa=str(kb0),
            first_reflection=[[str(first[i,j])for j in range(3)]for i in range(3)],
            full_background=[[str(full[i,j])for j in range(3)]for i in range(3)])
    return rows


def e_even_row(Q,m,feature):
    assert m>=2 and m%2==0
    env=load('advance_E_scalar_square_root',PUSH/'tools/envelopes.py')
    x=env.sqrt_upper(F(1,2))
    weights={v:(x if not any(v)else 1/x if all(v)else F(1))
             for v in product((0,1),repeat=m)}
    assert all(weights[v]*weights[tuple(1-i for i in v)]>=1 for v in weights)
    diagonal={v:F(0)for v in product(range(3),repeat=m)}
    coefficients={}
    for v,w in weights.items():
        diagonal[v]+=w/2
        diagonal[tuple(2*i for i in v)]+=w/2
        for mask in product((0,1),repeat=m):
            word=tuple(v[j]if mask[j]else 2 for j in range(m))
            coefficients[word]=coefficients.get(word,F(0))+w*(-1)**(m-sum(mask))
    mass=sum(map(abs,coefficients.values()),F(0))
    assert max(diagonal.values())==x
    assert mass==2**m*(2**m-2+x+1/x)
    old=F(feature['Gamma_E'])**m*x
    kappa=min(old,cap(list(diagonal.values()),0,m,feature))
    return dict(m=m,x=str(x),weights={''.join(map(str,v)):str(w)for v,w in weights.items()},
                kappa=str(kappa),unweighted_kappa=str(old),mass=str(mass))


def explicit_e_table(Q):
    """Only the E rows consumed by advance closing; F rows are supplied anew."""
    Q=int(Q);assert Q>=MINIMUM
    feature=feature_bounds(Q)
    return dict(status='PASS_EXPLICIT_E_ENVELOPES_EXTENDED_DOMAIN',Q=Q,Z='1',
        minimum_Q=MINIMUM,rho_pair=str(feature['rho_pair']),
        frame_F=str(feature['Gamma_F']),frame_E=str(feature['Gamma_E']),
        eta_pair=str(feature['eta_pair']),general=[],
        matching_pairs=e_pair_rows(Q,feature),
        even_matching=[e_even_row(Q,m,feature)for m in(4,6)],
        source_sha256={str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest()
            for p in(Path(__file__),AREA/'local/low_domain.py',
                     AREA/'local/LOW_DOMAIN_AUDIT.md',
                     FROZEN/'envelopes/weighted_frames.py')})


@lru_cache(maxsize=64)
def envelope_table(Q):
    assert int(Q)==Q and Q>=MINIMUM
    return historical_table(int(Q))if Q>=2**24 else explicit_e_table(int(Q))
