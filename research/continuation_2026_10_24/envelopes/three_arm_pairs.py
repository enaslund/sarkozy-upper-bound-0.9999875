#!/usr/bin/env python3
"""Exact FF/FE envelopes for three F arms, with auxiliary positive features.

The required F arms are H1,H2,K12 with norms v,u,w. K01 can be included
as an auxiliary positive diagonal; its required arm norm is zero. This
also tests a larger envelope family at the pure endpoint u=0.
"""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import argparse
import json
import sys
sys.dont_write_bytecode=True
from raw_envelopes import ROOT


class Pair:
    def __init__(self,kind,arms,rho=F(0),graph=None,auxiliary=True):
        assert kind in ('FF','FE')
        self.kind=kind
        self.arms=tuple(map(F,arms))
        assert len(self.arms)==3 and min(self.arms)>=0
        self.alpha={i:a for i,a in zip((1,2,3),self.arms) if a>0}
        self.rho=F(rho);eta=2*self.rho/(1-self.rho**2)
        self.features=range(5 if auxiliary else 4)
        self.labels=([(i,j) for i in self.features for j in self.features if i<=j]
                     if kind=='FF' else list(product(self.features,range(2))))
        self.index={v:i for i,v in enumerate(self.labels)}
        self.N=len(self.labels)
        self.fc=((1,0,0,0,0,-1),(0,1,0,0,0,-1),(0,0,1,0,0,-1),
                 (0,-1/(1+self.rho),-1/(1+self.rho),1,0,(1-self.rho)/(1+self.rho)),
                 (-1/(1+self.rho),-1/(1+self.rho),0,0,1,(1-self.rho)/(1+self.rho)))
        self.fd=((1,0,0,0,0),(0,1,0,0,0),(0,0,1,0,0),
                 (0,eta,eta,1,0),(eta,eta,0,0,1))
        self.ec=((1,0,-1),(0,1,-1))
        self.ed=((1,0,0),(0,1,0))
        actual=list(product(range(5),range(5 if kind=='FF' else 3)))
        couplings=list(product(range(6),range(6 if kind=='FF' else 3)))
        right=self.features if kind=='FF' else range(2)
        pre=[];cmat=[]
        for a,b in actual:
            row=[F(0)]*self.N
            for i,j in product(self.features,right):
                key=tuple(sorted((i,j))) if kind=='FF' else (i,j)
                row[self.index[key]]+=self.fd[i][a]*(self.fd[j][b] if kind=='FF' else self.ed[j][b])
            pre.append(row)
        for a,b in couplings:
            row=[F(0)]*self.N
            for i,j in product(self.features,right):
                key=tuple(sorted((i,j))) if kind=='FF' else (i,j)
                row[self.index[key]]+=self.fc[i][a]*(self.fc[j][b] if kind=='FF' else self.ec[j][b])
            cmat.append(row)
        self.cmat=cmat
        fp=(2,1,0,4,3);e0=(0,2,1);e1=(2,1,0)
        ix={v:i for i,v in enumerate(actual)}
        first=[[F(0)]*self.N for _ in actual]
        full=[[F(0)]*self.N for _ in actual]
        for (a,b),row in zip(actual,pre):
            images=((a,b),(fp[a],fp[b] if kind=='FF' else e0[b]))
            for image in images:
                target=first[ix[image]]
                for j,c in enumerate(row):target[j]+=c/2
            if kind=='FE':
                images=((a,b),(fp[a],e0[b]),(a,e1[b]),(fp[a],e1[e0[b]]))
                for image in images:
                    target=full[ix[image]]
                    for j,c in enumerate(row):target[j]+=c/4
        if graph is not None:
            from weighted_frames import tensor_graph,graph_bounds
            gf,ge=graph_bounds(graph)
            def apply(matrix):
                cols=[tensor_graph([row[j] for row in matrix],
                                  [gf,gf if kind=='FF' else ge]) for j in range(self.N)]
                return [[col[i] for col in cols] for i in range(len(matrix))]
            first=apply(first)
            if kind=='FE':full=apply(full)
        self.first=first
        self.full=full if kind=='FE' else first
        self.constraints=[]
        if kind=='FE':
            for b in (0,1):
                target=self.index[0,b]
                terms=[(self.index[i,1-b],a*a) for i,a in self.alpha.items()]
                self.constraints.append((target,terms))
        else:
            terms={}
            for i,ai in self.alpha.items():
                for j,aj in self.alpha.items():
                    index=self.index[tuple(sorted((i,j)))]
                    terms[index]=terms.get(index,F(0))+ai*ai*aj*aj
            self.constraints.append((self.index[0,0],list(terms.items())))
            self.constraints.append((None,[(self.index[0,i],a*a)for i,a in self.alpha.items()]))

    def certify(self,weights):
        weights=tuple(map(F,weights))
        assert len(weights)==self.N and min(weights)>=0
        slacks=[]
        for target,terms in self.constraints:
            assert all(weights[i]>0 for i,c in terms)
            slack=((weights[target] if target is not None else F(1))-
                   sum((c/weights[i] for i,c in terms),F(0)))
            assert slack>=0,(self.kind,float(slack))
            slacks.append(slack)
        def dot(row):return sum((x*y for x,y in zip(row,weights)),F(0))
        kh=max(map(dot,self.first));kb=max(map(dot,self.full))
        assert kh>=kb>=0
        mass=sum((abs(dot(row)) for row in self.cmat),F(0))
        return dict(kind=self.kind,arms=list(map(str,self.arms)),
                    labels=[list(x)for x in self.labels],weights=list(map(str,weights)),
                    kappa=str(kh),invariant_kappa=str(kb),mass=str(mass),
                    schur_slacks=list(map(str,slacks)))

    def optimize(self,expU='2.18',background='1.47',R='.00016',start=None):
        import numpy as np
        from scipy.optimize import minimize,LinearConstraint
        N=self.N
        c=np.array(self.cmat,dtype=float);d=np.array(self.first,dtype=float);b=np.array(self.full,dtype=float)
        extra=2 if self.kind=='FE' else 1
        num=N+extra+len(c)
        if start is None:
            size=sum(a*a for a in self.arms)
            if self.kind=='FE':size=F(str(float(size)**.5))
            weights=np.array([float(size) if all(i in [0,*self.alpha] for i in label)
                              else 0.0 for label in self.labels])
        else:weights=np.array([float(F(value))for value in start])
        x=np.r_[weights,float(max(d@weights)),
                *([float(max(b@weights))] if extra==2 else []),np.abs(c@weights)]
        objective=np.zeros(num)
        objective[N]=float(F(expU)-F(background)) if extra==2 else float(F(expU))
        if extra==2:objective[N+1]=float(F(background))
        objective[N+extra:]=float(F(R))
        linear=[]
        for row in d:
            v=np.zeros(num);v[:N]=-row;v[N]=1;linear.append(v)
        if extra==2:
            for row in b:
                v=np.zeros(num);v[:N]=-row;v[N+1]=1;linear.append(v)
        for j,row in enumerate(c):
            for sign in (-1,1):
                v=np.zeros(num);v[:N]=sign*row;v[N+extra+j]=1;linear.append(v)
        def gate(x):
            return np.array([(x[target] if target is not None else 1.0)-
                sum(float(coef)/x[i] for i,coef in terms)
                for target,terms in self.constraints])
        def jac(x):
            out=np.zeros((len(self.constraints),num))
            for j,(target,terms)in enumerate(self.constraints):
                if target is not None:out[j,target]=1
                for i,coef in terms:out[j,i]+=float(coef)/x[i]**2
            return out
        required={i for target,terms in self.constraints for i,c in terms}
        required|={target for target,terms in self.constraints if target is not None}
        bounds=[(1e-13 if i in required else 0,None)for i in range(N)]+[(0,None)]*(num-N)
        for i in required:
            if x[i]<1e-13:x[i]=1e-13
        result=minimize(lambda z:objective@z,x,jac=lambda z:objective,
            method='SLSQP',bounds=bounds,
            constraints=[LinearConstraint(np.array(linear),0,np.inf),
                         dict(type='ineq',fun=gate,jac=jac)],
            options=dict(maxiter=1500,ftol=2e-13))
        weights=[F(max(0,round(float(v)*10**11)),10**11)for v in result.x[:N]]
        for i in required:weights[i]=max(weights[i],F(1,10**11))
        scale=F(1)
        from raw_envelopes import load,FROZEN
        env=load('three_arm_round',FROZEN/'tools/envelopes.py')
        for target,terms in self.constraints:
            subtotal=sum((coef/weights[i]for i,coef in terms),F(0))
            needed=(env.sqrt_upper(subtotal/weights[target],10**20)
                    if target is not None else subtotal)
            scale=max(scale,needed)
        weights=[v*scale*(1+F(1,10**20)) for v in weights]
        certificate=self.certify(weights)
        kh,kb,mass=(F(certificate[k])for k in ('kappa','invariant_kappa','mass'))
        cost=kh*(F(expU)-F(background))+kb*F(background)+mass*F(R)
        return dict(status='PASS_THREE_ARM_PAIR_ENVELOPE',certificate=certificate,
                    objective=str(cost),scipy=dict(success=bool(result.success),
                    iterations=int(result.nit),message=str(result.message),
                    minimum_constraint=float(min(gate(result.x)))))


def compute(t=F(0),kind='FE',auxiliary=True):
    t=F(t)
    assert 0<=t<F(1,9)
    pair=Pair(kind,(1-5*t,4*t,1-9*t),auxiliary=auxiliary)
    result=pair.optimize()
    result['t']=str(t)
    result['auxiliary']=auxiliary
    return result


def recertify_pairs(Q,weights):
    """Check frozen rational pair weights at Q, with no optimizer dependency.

    `weights` maps FF and FE to either weight lists or full certificates.
    The returned rows are directly usable as Candidate envelope overrides.
    """
    from weighted_frames import feature_bounds
    feature=feature_bounds(int(Q))
    result={}
    for kind in ('FF','FE'):
        row=weights[kind]
        values=row['weights'] if isinstance(row,dict) else row
        pair=Pair(kind,(1,0,1),rho=F(feature['rho_pair']),
                  graph=feature,auxiliary=True)
        result[kind]=pair.certify(values)
        result[kind]['Q']=int(Q)
        result[kind]['all_features_centered']=True
    if 'F4'in weights:
        from auxiliary_quartic import recertify_quartic
        result['F4']=recertify_quartic(Q,weights['F4'])
    for n in(1,2,3):
        key=f'F{n}E{4-n}'
        if key in weights:
            from auxiliary_mixed_quartic import recertify
            result[key]=recertify(Q,n,4-n,weights[key])
    return result


def pure_optimized_pairs(Q,U,S,R,seed=None):
    """Optimize exact pure pair witnesses for one scalar context.

    U,S,R may be outward intervals or exact rationals. Optimizer inputs
    choose weights only; `certify` independently recomputes all rational
    Schur gates, actual feature-frame caps, and collected coupling masses.
    Reuse the resulting rational weights through `recertify_pairs` to
    verify a selected witness without NumPy or SciPy.
    """
    from weighted_frames import feature_bounds
    from restoration import I
    from prime_envelope import exp
    def as_interval(value):
        return value if isinstance(value,I) else I(F(value))
    U,S,R=map(as_interval,(U,S,R))
    e,b=exp(U),exp((U-S/4)/2)
    assert e.lo>=b.hi and R.lo>=0
    feature=feature_bounds(int(Q))
    result={}
    for kind in ('FF','FE'):
        pair=Pair(kind,(1,0,1),rho=F(feature['rho_pair']),
                  graph=feature,auxiliary=True)
        previous=seed.get(kind) if seed else None
        start=(previous['weights'] if isinstance(previous,dict) else previous)
        optimized=pair.optimize(str(e.hi),str(b.hi),str(R.hi),start=start)
        row=optimized['certificate']
        # A valid seed can be retained if a numerical search terminates at
        # a less efficient feasible point. Compare the whole priced row.
        if start is not None:
            try:
                old=pair.certify(start)
            except AssertionError:
                old=None
            if old is not None:
                def objective(v):
                    kh,kb,mass=(F(v[k]) for k in ('kappa','invariant_kappa','mass'))
                    return kh*(F(e.hi)-F(b.hi))+kb*F(b.hi)+mass*F(R.hi)
                if objective(old)<objective(row):row=old
        row=dict(row,Q=int(Q),all_features_centered=True)
        result[kind]=row
    if seed and 'F4'in seed:
        from auxiliary_quartic import recertify_quartic
        result['F4']=recertify_quartic(Q,seed['F4'])
    for n in(1,2,3):
        key=f'F{n}E{4-n}'
        if seed and key in seed:
            from auxiliary_mixed_quartic import recertify
            result[key]=recertify(Q,n,4-n,seed[key])
    return result


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--t',default='0')
    parser.add_argument('--kind',choices=('FF','FE'),default='FE')
    parser.add_argument('--no-auxiliary',action='store_true')
    args=parser.parse_args()
    record=compute(F(args.t),args.kind,not args.no_auxiliary)
    suffix=str(F(args.t)).replace('/','_')
    suffix+=('_noaux' if args.no_auxiliary else '')
    Path(__file__).with_name(f'three_arm_{args.kind}_t{suffix}.json').write_text(json.dumps(record,indent=2)+'\n')
    print(record['status'],args.kind,args.t,record['scipy'])
    print({k:float(F(record['certificate'][k]))for k in ('kappa','invariant_kappa','mass')})
