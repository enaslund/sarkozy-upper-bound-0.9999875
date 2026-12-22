#!/usr/bin/env python3
"""Use actual diagonal weights inside the feature Gram bound.

If feature cross-norms are bounded by a nonnegative matrix G, an envelope
sum d_i V_i V_i* has norm at most rho(G diag(d)), hence at most max(G d).
The tensor G is applied exactly without constructing a dense matrix.
This improves multiplying max(d) by a separate global frame constant.
"""
from copy import deepcopy
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import prod
from pathlib import Path
import argparse
import hashlib
import json
import sys
sys.dont_write_bytecode=True
from raw_envelopes import ROOT,table,load,FROZEN
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'local'))
from actual_features import feature_bounds
from raw_prices import upper


def graph_bounds(feature):
    A,B,C,D=(upper(feature[k]) for k in ('A','B','C','D'))
    gf=[[F(int(i==j)) for j in range(5)] for i in range(5)]
    for i,j,value in ((0,1,B),(1,2,B),(0,2,A),(0,3,C),(2,4,C),(3,4,D)):
        gf[i][j]=gf[j][i]=value
    rho=F(1,int(feature['Q'])-1)
    ge=[[F(1) if i==j else rho for j in range(3)] for i in range(3)]
    return gf,ge


def tensor_graph(vector,graphs):
    """Kronecker multiplication in last-index-fastest tensor order."""
    out=list(map(F,vector))
    dimensions=[len(g) for g in graphs]
    assert len(out)==prod(dimensions)
    stride=1
    for dim,graph in reversed(list(zip(dimensions,graphs))):
        result=[F(0)]*len(out)
        block=dim*stride
        for start in range(0,len(out),block):
            for tail in range(stride):
                for i in range(dim):
                    result[start+i*stride+tail]=sum(
                        (graph[i][j]*out[start+j*stride+tail]
                         for j in range(dim) if graph[i][j]),F(0))
        out=result
        stride*=dim
    return out


def cap(diagonal,n,m,feature):
    gf,ge=graph_bounds(feature)
    vector=list(map(F,diagonal))
    assert min(vector)>=0
    transformed=tensor_graph(vector,[gf]*n+[ge]*m)
    return max(transformed)


def general_diagonal(row,rho):
    n,m=row['n'],row['m']
    k,lam=F(row['k']),F(row['lambda_mask'])
    eta=2*rho/(1-rho*rho)
    af=(1,1+eta,eta,1,0);lf=(0,1+eta,eta,1,0)
    pf=(1,0,0,0,0);ae=(1,1,0);p0=(1,0,0);p1=(0,1,0)
    fp=(2,1,0,4,3);ep=(0,2,1)
    def mono(f,e,v):
        return prod(f[x] for x in v[:n])*prod(e[x] for x in v[n:])
    result=[]
    for v in product(*([range(5)]*n+[range(3)]*m)):
        vr=tuple(fp[x] for x in v[:n])+tuple(ep[x] for x in v[n:])
        d=k*lam*(mono(af,ae,v)+mono(af,ae,vr))
        d+=k*(1-lam)*(mono(lf,p0,v)+mono(lf,p0,vr)+
                       mono(pf,p1,v)+mono(pf,p1,vr))
        d-=k*int(v==(1,)*n+(0,)*m)
        assert d>=0
        result.append(d)
    return result


def mixed_diagonals(weights,rho):
    eta=2*rho/(1-rho*rho)
    weights=[list(map(F,weights[i:i+2])) for i in (0,2,4)]
    fd=((1,0,0,0,0),(0,1,0,0,0),(0,eta,eta,1,0))
    diag=[[sum((weights[i][b]*fd[i][a] for i in range(3)),F(0))
           if b<2 else F(0) for b in range(3)] for a in range(5)]
    first=[[F(0)]*3 for _ in range(5)]
    full=[[F(0)]*3 for _ in range(5)]
    fp=(2,1,0,4,3);e0=(0,2,1);e1=(2,1,0)
    for a,b in product(range(5),range(3)):
        for i,j in ((a,b),(fp[a],e0[b])):
            first[i][j]+=diag[a][b]/2
        for i,j in ((a,b),(fp[a],e0[b]),(a,e1[b]),(fp[a],e1[e0[b]])):
            full[i][j]+=diag[a][b]/4
    return [v for row in first for v in row],[v for row in full for v in row]


def even_diagonal(row):
    m=row['m'];zero=(F(0),)*3**m
    arrays={v:F(0) for v in product(range(3),repeat=m)}
    for key,value in row['weights'].items():
        v=tuple(map(int,key));weight=F(value)
        arrays[v]+=weight/2
        arrays[tuple(2*x for x in v)]+=weight/2
    return [arrays[v] for v in product(range(3),repeat=m)]


def refine(raw,feature):
    result=deepcopy(raw)
    assert raw['Q']==feature['Q']
    rho=F(raw['rho_pair'])
    assert rho>=F(feature['rho_pair'])
    assert F(raw['frame_F'])>=F(feature['Gamma_F'])
    assert F(raw['frame_E'])>=F(feature['Gamma_E'])
    checks=[]
    def improve(row,diagonal,n,m,key='kappa'):
        old=F(row[key]);new=cap(diagonal,n,m,feature)
        chosen=min(old,new)
        row[key]=str(chosen)
        row['unweighted_'+key]=str(old)
        checks.append(dict(n=n,m=m,key=key,old=str(old),
                           row_cap=str(new),chosen=str(chosen)))
    for row in result['general']:
        improve(row,general_diagonal(row,rho),row['n'],row['m'])
    first,full=mixed_diagonals(result['mixed']['weights'],rho)
    improve(result['mixed'],first,1,1)
    improve(result['mixed'],full,1,1,'invariant_kappa')
    # The E-only separate frame already uses the negative exact correlation.
    # Keep it whenever this positive-entry bound is less efficient.
    for row in result['matching_pairs'].values():
        improve(row,[F(v) for r in row['first_reflection'] for v in r],0,2)
        improve(row,[F(v) for r in row['full_background'] for v in r],0,2,
                'invariant_kappa')
    for row in result['even_matching']:
        improve(row,even_diagonal(row),0,row['m'])
    assert F(result['mixed']['kappa'])>=F(result['mixed']['invariant_kappa'])
    result['status']='PASS_WEIGHTED_FEATURE_FRAME_ENVELOPES'
    result['weighted_frame_checks']=checks
    result['weighted_frame_sources']={str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest()
        for p in (Path(__file__),Path(__file__).parents[1]/'local/actual_features.py',
                  Path(__file__).parents[1]/'local/ACTUAL_PAIR_IDENTITIES.md')}
    return result


@lru_cache(maxsize=32)
def compute(Q=39903170):
    feature=feature_bounds(Q)
    raw=table(Q,rho=feature['rho_pair'],frame=feature['Gamma_F'],
              frame_e=feature['Gamma_E'])
    return refine(raw,feature)


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--Q',type=int,default=39903170)
    args=parser.parse_args()
    result=compute(args.Q)
    Path(__file__).with_name(f'weighted_frames_Q{args.Q}.json').write_text(
        json.dumps(result,indent=2)+'\n')
    print(result['status'])
    for row in result['weighted_frame_checks']:
        print(row['n'],row['m'],row['key'],float(F(row['old'])-F(row['chosen'])))
