#!/usr/bin/env python3
"""Exact independent chamber matrix orders for two selected parameters.

This is a finite rational matrix proof, not a numerical eigenvalue
estimate. The physical covariance, frames and fixed-half error prices
remain the premises of the coherent39 law and parameter theorem.
"""
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import argparse,json
from check_finite_coherent_39_layer import dictionary,authenticate

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
PARAMETER=F(67,40)
CAPS={F(67,40):F(541674864,100000000),
      F(3337,2048):F(541731064,100000000)}


def gate(parameter=PARAMETER):
    t=F(parameter)
    assert t in CAPS
    cap=CAPS[t]
    physical,_=dictionary()
    supports=[tuple(s)for k in range(1,7)for s in combinations(range(6),k)]
    index={s:i for i,s in enumerate(supports)}
    n=len(supports)
    coefficients=[[F(0)for _ in range(n)]for _ in range(n)]
    for vertices,value in physical.items():
        left=tuple(sorted(v for v in vertices if v<6))
        right=tuple(sorted(2*(5-v//2)+v%2 for v in vertices if v>=6))
        coefficients[index[left]][index[right]]+=value
    assert coefficients==[list(x)for x in zip(*coefficients)]
    edges={(2*a+i,2*b+j)for a,b in
           ((0,2),(2,4),(4,0),(1,5),(5,3),(3,1))
           for i in (0,1)for j in (0,1)}
    reflect=lambda v:2*(5-v//2)+v%2
    cross=[[int((i,reflect(j))in edges)-int((reflect(j),i)in edges)
            for j in range(6)]for i in range(6)]
    real=[[F(0)for _ in range(n)]for _ in range(n)]
    imaginary=[[F(0)for _ in range(n)]for _ in range(n)]
    for i in range(6):
        for j in range(6):
            imaginary[index[(i,)]][index[(j,)]]=F(cross[i][j])
    for support in supports:
        if len(support)<2:continue
        for j in range(6):
            entry=1
            for i in support:entry*=cross[i][j]
            real[index[support]][index[(j,)]]=F(entry)
            real[index[(j,)]][index[support]]=F(entry)
    assert real==[list(row)for row in zip(*real)]
    assert imaginary==[[-x for x in row]for row in zip(*imaginary)]
    active=[i for i in range(n)if any(real[i])or any(imaginary[i])or any(coefficients[i])]
    eta,sigma=F(1,100),F(13,75)
    mass=1+eta+sigma*t*t
    strength=2*t/mass
    expected={F(67,40):(F(179557,120000),F(402000,179557)),
              F(3337,2048):(F(18499237,12582912),F(41005056,18499237))}
    assert (mass,strength)==expected[t]
    m=len(active)
    re=[[real[i][j]+strength*coefficients[i][j]+cap*int(i==j)
         for j in active]for i in active]
    im=[[imaginary[i][j]for j in active]for i in active]
    matrix=[re[i]+[-x for x in im[i]]for i in range(m)]
    matrix += [im[i]+re[i]for i in range(m)]
    assert len(matrix)==56
    assert matrix==[list(row)for row in zip(*matrix)]
    # Independent LDL construction, followed by exact reconstruction.
    dimension=len(matrix)
    lower=[[F(int(i==j))for j in range(dimension)]for i in range(dimension)]
    diagonal=[]
    for j in range(dimension):
        pivot=matrix[j][j]-sum(lower[j][k]**2*diagonal[k]for k in range(j))
        assert pivot>0,(j,pivot)
        diagonal.append(pivot)
        for i in range(j+1,dimension):
            numerator=matrix[i][j]-sum(lower[i][k]*lower[j][k]*diagonal[k]for k in range(j))
            lower[i][j]=numerator/pivot
    for i in range(dimension):
        for j in range(i+1):
            assert matrix[i][j]==sum(lower[i][k]*diagonal[k]*lower[j][k]for k in range(j+1))
    # The separately authenticated invariant-mean order stays below
    # this selected nontrivial-sector cap; no invariant block is lost.
    invariant=strength*(16*F(7,100)+F(21,100))
    assert invariant<F(16,5)<cap
    return dict(parameter=str(t),positive_floor=str(eta),formal_mass=str(mass),
        strength=str(strength),negative_coefficient=str(cap),
        decimal_coefficient=f'{float(cap):.8f}',dimension=dimension,
        minimum_ldl_pivot=str(min(diagonal)),
        ldl_diagonal_sha256=sha256('\n'.join(map(str,diagonal)).encode()).hexdigest(),
        exact_reconstruction_entries=dimension*(dimension+1)//2,
        invariant_negative_upper=str(invariant),
        active_half_supports=[list(supports[i])for i in active])


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--output',type=Path,required=True)
    args=ap.parse_args()
    primitive=authenticate(HERE/'check_coherent_39_all_cuts.json',
                           'PASS_EXACT_39_COHERENT_ALL_CUT_GATES')
    result=dict(status='PASS_EXACT_SELECTED_COHERENT39_CHAMBER_MATRIX',
        scope='Two selected rational leading matrix orders; rooted finite remainders, physical marginals and native completion remain separate.',
        rows={str(t):gate(t)for t in CAPS})
    pins=dict(primitive['source_sha256'])
    for path in (Path(__file__),HERE/'check_finite_coherent_39_layer.py',
                 HERE/'check_coherent_39_all_cuts.json',HERE/'COHERENT_39_PARAMETER.md'):
        pins[str(path.relative_to(ROOT))]=sha256(path.read_bytes()).hexdigest()
    result['source_sha256']=pins
    args.output.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(dict(status=result['status'],rows={
        t:{k:v for k,v in row.items()if k!='active_half_supports'}
        for t,row in result['rows'].items()})))


if __name__=='__main__':main()
