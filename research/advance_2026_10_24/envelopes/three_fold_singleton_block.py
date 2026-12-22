#!/usr/bin/env python3
"""Exact 3F1E singleton-algebra witness with integer Gram certificates.

Floating Cholesky is only a proposed factor.  Positivity is proved by an
exact integer diagonally-dominant residual, and replay needs no numpy.
"""
from fractions import Fraction as F
from itertools import product,permutations
from math import ceil,lcm,prod
from pathlib import Path
import argparse,json,sys
sys.dont_write_bytecode=True
from envelope_domain import feature_bounds
from singleton_psd_pairs import psd


def zero(n):return [[F(0)for _ in range(n)]for _ in range(n)]
def norm_gate(A,k):return psd([[F(i==j)*k-v for j,v in enumerate(row)]for i,row in enumerate(A)])


def integer_gram_gate(A,record):
    G=int(record['grid']);L=record['lower'];N=len(A)
    assert G>0 and len(L)==N and all(len(row)==i+1 for i,row in enumerate(L))
    assert all(isinstance(v,int)for row in L for v in row)
    rows=[0]*N;diag=[]
    for i in range(N):
        for j in range(i+1):
            target=A[i][j]*G*G;assert target.denominator==1
            residual=target.numerator-sum(L[i][k]*L[j][k]for k in range(j+1))
            if i==j:diag.append(residual)
            else:rows[i]+=abs(residual);rows[j]+=abs(residual)
    assert all(d>=r for d,r in zip(diag,rows))
    return min(d-r for d,r in zip(diag,rows))


def propose_gram(A):
    import numpy as np
    N=len(A);matrix=np.array(A,dtype=float)
    margin=float(np.linalg.eigvalsh(matrix)[0]);assert margin>1e-10
    lower=np.linalg.cholesky(matrix-min(margin/2,1e-8)*np.eye(N))
    denominator=lcm(*(v.denominator for row in A for v in row))
    G=denominator*10**6
    result=dict(grid=G,lower=[[round(F.from_float(float(lower[i,j]))*G)for j in range(i+1)]for i in range(N)])
    result['residual_diagonal_margin']=str(integer_gram_gate(A,result))
    return result


class ThreeFoldBlock:
    def __init__(self,Q,t):
        self.Q=int(Q);self.t=F(t);f=feature_bounds(Q);rho=F(f['rho_pair'])
        self.rho=rho;self.eta=2*rho/(1-rho*rho)
        self.frame=F(f['Gamma_F'])**3*F(f['Gamma_E'])
        self.labels=list(product(range(5),repeat=3));self.ix={w:i for i,w in enumerate(self.labels)}
        self.entries=[(i,j)for i,a in enumerate(self.labels)for j,b in enumerate(self.labels)if i<=j and
            all((u<3 and v<3)or u==v for u,v in zip(a,b))]
        index={v:i for i,v in enumerate(self.entries)};todo=set(range(len(self.entries)));self.groups=[]
        while todo:
            k=min(todo);i,j=self.entries[k];a,b=self.labels[i],self.labels[j]
            orbit={index[tuple(sorted((self.ix[tuple(a[k]for k in p)],self.ix[tuple(b[k]for k in p)])))]for p in permutations(range(3))}
            self.groups.append(tuple(sorted(orbit)));todo-=orbit
        self.variables=list(product(range(3),range(len(self.groups))))
        self.blocks={}
        for i,a in enumerate(self.labels):self.blocks.setdefault(tuple(0 if v<3 else v for v in a),[]).append(i)
        representatives={}
        for key,indices in self.blocks.items():representatives.setdefault(tuple(sorted(key)),indices)
        self.representatives=list(representatives.values())
        self.active=[i for i,a in enumerate(self.labels)if 4 not in a]
        self.ref=[self.ix[tuple((2,1,0,4,3)[v]for v in a)]for a in self.labels]
        self.tensors=[]
        # Gauge each pure-pair feature by i.  Then iF is a real star;
        # the algebra D commutes with this diagonal gauge.
        for negatives in(0,1):
            stars=[]
            for axis in range(3):
                sign=-1 if axis<negatives else 1
                star=zero(5)
                for j,v in((1,F(-sign)),(2,-sign*self.t),(3,1-self.t)):
                    star[0][j]=star[j][0]=v
                stars.append(star)
            self.tensors.append([[ -prod(stars[k][a[k]][b[k]]for k in range(3))
                for b in(self.labels[j]for j in self.active)]for a in(self.labels[i]for i in self.active)])

    def matrices(self,weights):
        D=[zero(125)for _ in range(3)]
        for(e,g),w in zip(self.variables,map(F,weights)):
            for v in self.groups[g]:
                i,j=self.entries[v];D[e][i][j]=D[e][j][i]=w
        return D

    def augment(self,A):
        out=[row[:]for row in A]
        for axis in range(3):
            new=[row[:]for row in out]
            for i,a in enumerate(self.labels):
                for j,b in enumerate(self.labels):
                    if not out[i][j]or a[axis]!=b[axis]or a[axis]<3:continue
                    for v in((1,2)if a[axis]==3 else(0,1)):
                        x=list(a);y=list(b);x[axis]=y[axis]=v
                        new[self.ix[tuple(x)]][self.ix[tuple(y)]]+=self.eta*out[i][j]
            out=new
        return out

    def first(self,D):
        aug=list(map(self.augment,D));ep=(0,2,1)
        return [[[(A[i][j]+aug[ep[e]][self.ref[i]][self.ref[j]])/2
            for j in range(125)]for i in range(125)]for e,A in enumerate(aug)]

    def phase_gates(self,D):
        A=[[D[0][i][j]for j in self.active]for i in self.active]
        B=[[D[1][i][j]for j in self.active]for i in self.active]
        N=len(self.active)
        return [[[*A[i],*T[i]]for i in range(N)]+[[*T[i],*B[i]]for i in range(N)]for T in self.tensors]

    def couplings(self,D):
        rho=self.rho;out={}
        def terms(i,j):
            if i<3 and j<3:return {3*i+j:F(1),11:F(-1)}
            a,b=(1,2)if i==3 else(0,1)
            return {9 if i==3 else 10:F(1),3*a+a:-1/(1+rho),3*b+b:-1/(1+rho),11:(1-rho)/(1+rho)}
        for e,A in enumerate(D):
            for i,a in enumerate(self.labels):
                for j,b in enumerate(self.labels):
                    w=A[i][j]
                    if not w:continue
                    for choices in product(*(tuple(terms(u,v).items())for u,v in zip(a,b))):
                        word=tuple(sorted(k for k,v in choices));value=w*prod(v for k,v in choices)
                        for ew,sgn in((e,1),(3,-1)):
                            key=(word,(ew,));out[key]=out.get(key,F(0))+sgn*value
        return {k:v for k,v in out.items()if v}

    def certify(self,weights,caps,grams):
        weights=list(map(F,weights));assert len(weights)==len(self.variables)
        D=self.matrices(weights)
        for A in D:
            for ix in self.representatives:assert psd([[A[i][j]for j in ix]for i in ix])
        phases=self.phase_gates(D);assert len(grams)==len(phases)==2
        for A,g in zip(phases,grams):integer_gram_gate(A,g)
        H=self.first(D);kh=F(caps['first']);kb0=F(caps['full'])
        for A in H:
            for ix in self.representatives:assert norm_gate([[A[i][j]for j in ix]for i in ix],kh)
        for perm in((2,1,0),(1,0,2)):
            for e in range(3):
                for ix in self.representatives:
                    assert norm_gate([[(H[e][i][j]+H[perm[e]][i][j])/2 for j in ix]for i in ix],kb0)
        kb=(3*kh+min(kb0,kh))/4
        coefficients=self.couplings(D);mass=sum(map(abs,coefficients.values()),F(0))
        inv=sum((abs(v)*F(1,4)*(F(1)if e[0]==3 else F(1,2)if e[0]in(1,2)else 0)
                 for (word,e),v in coefficients.items()),F(0))
        return dict(status='PASS_EXACT_THREE_FOLD_SINGLETON_BLOCK',envelope_family='three-fold-singleton-block-higher',
            n=3,m=1,Q=self.Q,t=str(self.t),F_groups=[list(v)for v in self.groups],
            F_entries=[list(v)for v in self.entries],variables=[list(v)for v in self.variables],
            weights=list(map(str,weights)),phase_gram_certificates=grams,
            frame=str(self.frame),unframed_caps=dict(first=str(kh),full=str(kb0)),
            kappa=str(self.frame*kh),invariant_kappa=str(self.frame*kb),mass=str(mass),
            one_cut_invariant_mass=str(inv),all_features_centered=True)


def certify_probe(probe):
    import numpy as np
    model=ThreeFoldBlock(probe['Q'],probe['t'])
    assert probe['n']==3 and probe['m']==1
    assert probe['F_groups']==[list(v)for v in model.groups]
    assert probe['F_entries']==[list(v)for v in model.entries]
    rounded=[F(round(v*10**10),10**10)for v in probe['weights']]
    bump=F(1,10**6)
    weights=rounded[:]
    for col,(e,g)in enumerate(model.variables):
        i,j=model.entries[model.groups[g][0]]
        if i==j:weights[col]+=bump
    D=model.matrices(weights);grams=[propose_gram(A)for A in model.phase_gates(D)]
    H=model.first(D)
    def cap(matrices):
        value=max(float(np.linalg.eigvalsh(np.array(A,dtype=float))[-1])for A in matrices)
        return F(ceil((value+1e-7)*10**10),10**10)
    kh=cap([[[A[i][j]for j in ix]for i in ix]for A in H for ix in model.representatives])
    kb=cap([[[(H[e][i][j]+H[p[e]][i][j])/2 for j in ix]for i in ix]
            for p in((2,1,0),(1,0,2))for e in range(3)for ix in model.representatives])
    return model.certify(weights,dict(first=kh,full=kb),grams)


def recertify(Q,t,row):
    assert F(t)==F(row['t'])and(row['n'],row['m'])==(3,1)
    model=ThreeFoldBlock(Q,t)
    assert row['F_groups']==[list(v)for v in model.groups]and row['F_entries']==[list(v)for v in model.entries]
    caps=row['unframed_caps']
    if Q!=row['Q']:
        old=ThreeFoldBlock(row['Q'],t);before=old.first(old.matrices(row['weights']));after=model.first(model.matrices(row['weights']))
        delta=max(sum(abs(a-b)for a,b in zip(ar,br))for A,B in zip(before,after)for ar,br in zip(A,B))
        caps={k:F(v)+delta for k,v in caps.items()}
    return model.certify(row['weights'],caps,row['phase_gram_certificates'])


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--probe',type=Path,required=True)
    p.add_argument('--output',type=Path,required=True);a=p.parse_args()
    cert=certify_probe(json.loads(a.probe.read_text()))
    a.output.write_text(json.dumps(cert,indent=2)+'\n')
    print(cert['status'],{k:float(F(cert[k]))for k in('kappa','invariant_kappa','mass')},flush=True)
