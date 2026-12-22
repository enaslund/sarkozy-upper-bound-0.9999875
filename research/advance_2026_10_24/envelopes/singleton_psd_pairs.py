#!/usr/bin/env python3
"""Real singleton-block PSD envelopes with bounded coupling variation.

All off-diagonal entries connect only singleton features. Pure-pair
features remain separate diagonal blocks. Both independent Paley phase
patterns are tested. Exact rational LDL gates validate rounded SDP
witnesses; no numerical eigenvalue is accepted as proof.
"""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import argparse
import json
import sys
sys.dont_write_bytecode=True
ROOT=Path(__file__).resolve().parents[3]
FROZEN=ROOT/'research/continuation_2026_10_24'
sys.path[:0]=[str(FROZEN/'envelopes')]
from envelope_domain import feature_bounds


def zero(n):return [[F(0)for j in range(n)]for i in range(n)]
def kron(a,b):return [[x*y for x in ar for y in br]for ar in a for br in b]
def add(a,b,sign=1):return [[x+sign*y for x,y in zip(ar,br)]for ar,br in zip(a,b)]


def psd(matrix):
    """Exact rational symmetric LDL, including zero-pivot consistency."""
    a=[row[:]for row in matrix];n=len(a)
    assert all(a[i][j]==a[j][i]for i in range(n)for j in range(n))
    for k in range(n):
        pivot=a[k][k]
        if pivot<0:return False
        if not pivot:
            if any(a[i][k]for i in range(k+1,n)):return False
            continue
        for i in range(k+1,n):
            for j in range(i,n):
                value=a[i][j]-a[i][k]*a[j][k]/pivot
                a[i][j]=a[j][i]=value
    return True


def realification(real,imag):
    n=len(real)
    return [[*(real[i]),*(-x for x in imag[i])]for i in range(n)]+[
            [*(imag[i]),*(real[i])]for i in range(n)]


class SingletonPSD:
    def __init__(self,kind,t,Q):
        assert kind in('FF','FE');self.kind=kind;self.t=F(t);self.Q=int(Q)
        assert 0<=self.t<=1
        feature=feature_bounds(Q);rho=F(feature['rho_pair']);eta=2*rho/(1-rho*rho)
        self.frame=F(feature['Gamma_F'])*(F(feature['Gamma_F'])if kind=='FF'else F(feature['Gamma_E']))
        self.tuples=list(product(range(5),range(5 if kind=='FF'else 3)))
        self.N=len(self.tuples);self.ix={v:i for i,v in enumerate(self.tuples)}
        def allowed(a,b):
            return all((x<3 and y<3)or x==y for x,y in zip(a,b))
        self.variables=[(i,j)for i,a in enumerate(self.tuples)for j,b in enumerate(self.tuples)
                        if i<=j and allowed(a,b)]
        self.index={v:i for i,v in enumerate(self.variables)}
        self.bases=[];self.first=[];self.full=[];cmat=[]
        fp=(2,1,0,4,3);ep=(0,2,1);sp=(2,1,0)
        reflect=[self.ix[fp[a],fp[b]if kind=='FF'else ep[b]]for a,b in self.tuples]
        second=[self.ix[a,sp[b]]for a,b in self.tuples]if kind=='FE'else range(self.N)
        def fmap(i,j,augmented):
            if i<3 and j<3:
                return {(i,j):F(1)}if augmented else {3*i+j:F(1),11:F(-1)}
            assert i==j and i in(3,4)
            u,v=(1,2)if i==3 else(0,1)
            if augmented:return {(i,i):F(1),(u,u):eta,(v,v):eta}
            return {9 if i==3 else 10:F(1),3*u+u:-1/(1+rho),
                    3*v+v:-1/(1+rho),11:(1-rho)/(1+rho)}
        def emap(i,j,augmented):
            return {(i,j):F(1)}if augmented else {3*i+j:F(1),9:F(-1)}
        for i,j in self.variables:
            base=zero(self.N);aug=zero(self.N);c=[F(0)]*(144 if kind=='FF'else 120)
            terms=[(i,j)]if i==j else[(i,j),(j,i)]
            for a,b in terms:
                base[a][b]=1
                x,y=self.tuples[a],self.tuples[b]
                fa=fmap(x[0],y[0],True)
                fb=fmap(x[1],y[1],True)if kind=='FF'else emap(x[1],y[1],True)
                for(u,cu),(v,cv)in product(fa.items(),fb.items()):
                    aug[self.ix[u[0],v[0]]][self.ix[u[1],v[1]]]+=cu*cv
                fa=fmap(x[0],y[0],False)
                fb=fmap(x[1],y[1],False)if kind=='FF'else emap(x[1],y[1],False)
                for(u,cu),(v,cv)in product(fa.items(),fb.items()):c[u*(12 if kind=='FF'else 10)+v]+=cu*cv
            first=[[(aug[a][b]+aug[reflect[a]][reflect[b]])/2 for b in range(self.N)]for a in range(self.N)]
            full=[[(first[a][b]+first[second[a]][second[b]])/2 for b in range(self.N)]for a in range(self.N)]
            self.bases.append(base);self.first.append(first);self.full.append(full);cmat.append(c)
        self.cmat=list(map(list,zip(*cmat)))
        self.tensors=[]
        for phase in(1,-1):
            fr=zero(5);fi=zero(5);m=1-self.t
            fr[3][0]=m;fr[0][3]=-m
            fi[0][1]=fi[1][0]=1;fi[0][2]=fi[2][0]=self.t
            if kind=='FF':rr=[row[:]for row in fr];ri=[[phase*v for v in row]for row in fi]
            else:
                rr=zero(3);ri=zero(3);ri[0][1]=ri[1][0]=phase
            real=add(kron(fr,rr),kron(fi,ri),-1)
            imag=add(kron(fr,ri),kron(fi,rr))
            self.tensors.append((real,imag))

    def combine(self,weights,kind):
        mats=getattr(self,kind)
        return [[sum((w*a[i][j]for w,a in zip(weights,mats)if w and a[i][j]),F(0))
                 for j in range(self.N)]for i in range(self.N)]

    def domination(self,weights):
        d=self.combine(weights,'bases')
        for real,imag in self.tensors:
            for sign in(-1,1):
                if not psd(realification(add(d,real,sign),[[sign*v for v in row]for row in imag])):return False
        return True

    def norm_gate(self,matrix,cap=None):
        if cap is None:
            import numpy as np
            value=float(np.linalg.eigvalsh(np.array(matrix,dtype=float))[-1])
            cap=F(int(value*10**9)+2,10**9)
            while not psd([[F(i==j)*cap-matrix[i][j]for j in range(self.N)]for i in range(self.N)]):cap+=F(1,10**8)
        else:cap=F(cap)
        assert psd([[F(i==j)*cap-matrix[i][j]for j in range(self.N)]for i in range(self.N)])
        return cap

    def certify(self,weights,caps=None):
        weights=list(map(F,weights));assert len(weights)==len(self.variables)
        assert self.domination(weights),'A rational phase/PSD domination gate failed.'
        kh=self.norm_gate(self.combine(weights,'first'),None if caps is None else caps['first'])
        kb=self.norm_gate(self.combine(weights,'full'),None if caps is None else caps['full'])
        mass=sum((abs(sum((c*w for c,w in zip(row,weights)),F(0)))for row in self.cmat),F(0))
        return dict(kind=self.kind,t=str(self.t),Q=self.Q,variables=[list(x)for x in self.variables],
                    envelope_family='singleton-block-PSD',
                    weights=list(map(str,weights)),unframed_caps=dict(first=str(kh),full=str(kb)),
                    frame=str(self.frame),kappa=str(self.frame*kh),invariant_kappa=str(self.frame*min(kh,kb)),
                    mass=str(mass),phase_patterns=[[1,1],[1,-1]],exact_psd_gates=6,
                    all_features_centered=True)

    def optimize(self,e,b,R):
        import numpy as np
        import cvxpy as cp
        w=cp.Variable(len(self.variables));kh=cp.Variable(nonneg=True);kb=cp.Variable(nonneg=True)
        c=np.array(self.cmat,dtype=float);mass=cp.Variable(len(c),nonneg=True)
        D=sum(wi*np.array(a,dtype=float)for wi,a in zip(w,self.bases))
        constraints=[c@w<=mass,-c@w<=mass]
        for real,imag in self.tensors:
            T=np.array(real,dtype=float)+1j*np.array(imag,dtype=float)
            constraints.extend([D-T>>0,D+T>>0])
        for name,k in [('first',kh),('full',kb)]:
            matrix=sum(wi*np.array(a,dtype=float)for wi,a in zip(w,getattr(self,name)))
            constraints.append(k*np.eye(self.N)-matrix>>0)
        objective=float(self.frame)*((float(F(e))-float(F(b)))*kh+float(F(b))*kb)+float(F(R))*cp.sum(mass)
        problem=cp.Problem(cp.Minimize(objective),constraints)
        problem.solve(solver='CLARABEL',tol_gap_abs=1e-9,tol_feas=1e-9,tol_gap_rel=1e-9,max_iter=200)
        assert w.value is not None
        base=[F(round(float(v)*10**10),10**10)for v in w.value]
        shift=F(1,10**8)
        for attempt in range(12):
            weights=base[:]
            for i in range(self.N):weights[self.index[i,i]]+=shift
            if self.domination(weights):break
            shift*=10
        else:raise AssertionError('Unable to certify rounded SDP witness')
        row=self.certify(weights)
        cost=F(row['kappa'])*(F(e)-F(b))+F(row['invariant_kappa'])*F(b)+F(row['mass'])*F(R)
        return dict(status='PASS_CONDITIONAL_SINGLETON_BLOCK_PSD',certificate=row,
                    optimizer_status=problem.status,objective=str(cost),diagonal_rounding_shift=str(shift))


def recertify(Q,t,row):
    assert F(t)==F(row['t'])
    model=SingletonPSD(row['kind'],t,Q)
    if Q==row['Q']:return model.certify(row['weights'],row['unframed_caps'])
    # The matrix changes only through the explicit leakage eta. A rational
    # absolute-row norm of its difference transports each old certified
    # cap to a new Q. The resulting cap is then tested again by exact LDL;
    # replay at a changed Q therefore also needs no numerical dependency.
    previous=SingletonPSD(row['kind'],t,row['Q']);weights=list(map(F,row['weights']))
    caps={}
    for name in('first','full'):
        old=previous.combine(weights,name);new=model.combine(weights,name)
        change=max(sum(abs(x-y)for x,y in zip(a,b))for a,b in zip(old,new))
        caps[name]=F(row['unframed_caps'][name])+change
    return model.certify(weights,caps)


if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('--t',default='3/10')
    parser.add_argument('--Q',type=int,default=25429506);parser.add_argument('--output',type=Path,required=True)
    args=parser.parse_args()
    from restoration import I
    from prime_envelope import exp
    a=json.loads((FROZEN/'artifacts/author.json').read_text());z=a['ledger']
    e=exp(I(F(z['U']['hi'])));b=exp((I(F(z['U']['hi']))-I(F(z['S']['hi']))/4)/2)
    result={}
    for kind in('FF','FE'):
        row=SingletonPSD(kind,args.t,args.Q).optimize(str(e.hi),str(b.hi),z['R']['hi'])
        result[kind]=row;args.output.write_text(json.dumps(result,indent=2)+'\n')
        print(kind,row['optimizer_status'],{k:float(F(row['certificate'][k]))for k in('kappa','invariant_kappa','mass')},flush=True)
