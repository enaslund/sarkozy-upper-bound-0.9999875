#!/usr/bin/env python3
"""Exact endpoint and physical-pattern gates for the actual five-feature proof.

The uniform-prime, perturbation, and block tensorization arguments are in
../H2_FURTHER.md.  This checker supplies arithmetic and finite geometry only.
"""
from fractions import Fraction as F
from hashlib import sha256
from itertools import permutations
from math import isqrt
from pathlib import Path
import json

Q = 39903170
RHO_PAIR = F('0.000000075182006554')
FRAME_F = F('1.000158531169')
GRID = 10**35


def sqrt_bounds(x):
    x = F(x)
    n = isqrt((x*GRID**2).__floor__())
    assert F(n*n, GRID**2) <= x < F((n+1)**2, GRID**2)
    return F(n, GRID), F(n+1, GRID)


def correlations(p):
    q = F(1,p)
    r = sqrt_bounds(q)[1]
    eta = 2*q/((1-3*q)*(1-4*q))
    assert eta < 1
    root = sqrt_bounds(1-eta)[0]
    base = r*sqrt_bounds(1+q)[1]/(1-q)
    pair = q*sqrt_bounds(1+q/(1-2*q)**2)[1]/(1-q)
    a = base+eta
    b = pair+eta
    c = (2*q*(1+base)/(1-3*q)+eta)/root
    cond = ((r+q)/(1-2*q)+q*q/(1-2*q)**2)/(1-q/(1-2*q))
    d = (cond+eta+eta*eta)/(1-eta)
    opposite = ((r*sqrt_bounds(1+q)[1]+2*q)/(1-3*q)+eta)/root
    return dict(q=q,r=r,eta=eta,rho02=a,rho01=b,pair_residual=c,
                conditional=d,opposite=opposite,
                frame=max(1+a+b+c,1+2*b,1+c+d))


def physical_patterns():
    folds = ((0,1,2,2,1,0),(1,0,0,1,2,2),(2,2,1,0,0,1))
    matches = ((0,1,1,2,2,0),(0,0,1,1,2,2))
    root = {(0,2),(2,4),(4,0),(1,5),(5,3),(3,1)}
    output = {}
    for h in (1,3,5):
        assert {((h-u)%6,(h-v)%6) for u,v in root} == root
        image = lambda p: tuple(p[(h-u)%6] for u in range(6))
        f = [folds.index(image(p)) for p in folds]
        e = []
        for p in matches:
            names = [s for s in permutations(range(3))
                     if tuple(s[x] for x in p) == image(p)]
            assert len(names) == 1
            e.append(names[0])
        output[str(h)] = dict(folds=f, matching_name_permutations=e)
    assert output['5']['folds'] == [0,2,1]
    assert output['3']['folds'][1] == 1
    assert output['1']['folds'][2] == 2
    assert output['5']['matching_name_permutations'][0] == (0,2,1)
    assert output['3']['matching_name_permutations'][0] == (2,1,0)
    return output


def compute():
    old = correlations(2**24)
    # 2**24 has exact r=1/4096; the old 2r gates remain very loose.
    assert old['opposite'] < F(2,4096)
    assert old['conditional'] < F(2,4096)
    c = correlations(Q)
    assert c['rho01'] < RHO_PAIR
    assert c['frame'] < FRAME_F
    assert c['opposite'] < F(1,6312)
    assert c['opposite'] < F(1,2)
    eta_pair = 2*RHO_PAIR/(1-RHO_PAIR**2)
    return dict(status='PASS_ACTUAL_FEATURE_ENDPOINTS_AND_PLACEMENTS',
                actual_prime_bounds={k:str(v) for k,v in c.items()},
                rho_pair=str(RHO_PAIR), frame_F=str(FRAME_F),
                eta_pair=str(eta_pair), physical_patterns=physical_patterns(),
                source_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
                scope='Arithmetic and pattern gates. Uniform correlation, actual-marginal transport, block tensorization, and positive-coupling proofs are in H2_FURTHER.md.')


if __name__ == '__main__':
    result = compute()
    Path(__file__).with_suffix('.json').write_text(json.dumps(result,indent=2)+'\n')
    print(result['status'], 'rho_pair=', result['rho_pair'], 'frame_F=', result['frame_F'])
