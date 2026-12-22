#!/usr/bin/env python3
"""Exploratory symmetric pure-F envelopes with auxiliary positive features.

All arithmetic in certify() is rational.  The numerical optimizer only
chooses weights; a complete theorem use still needs the scalar integration.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations_with_replacement
from math import factorial, comb
from pathlib import Path
import argparse
import json
import sys
sys.dont_write_bytecode=True
from three_arm_pairs import Pair
from weighted_frames import feature_bounds, graph_bounds


def orbit_size(label):
    answer=factorial(len(label))
    for i in set(label):answer//=factorial(label.count(i))
    return answer


def serial_label(label):
    return [serial_label(x)if isinstance(x,tuple)else x for x in label]


def polynomial(rows):
    out={():F(1)}
    for row in rows:
        new={}
        for label,coefficient in out.items():
            for i,value in enumerate(row):
                if value:
                    key=tuple(sorted((*label,i)))
                    new[key]=new.get(key,F(0))+coefficient*value
        out=new
    return out


class SymmetricEnvelope:
    def __init__(self,n,Q):
        assert n>=2 and n%2==0
        self.n=n;self.Q=int(Q)
        self.labels=list(combinations_with_replacement(range(5),n))
        self.index={v:i for i,v in enumerate(self.labels)}
        self.N=len(self.labels)
        feature=feature_bounds(Q)
        pair=Pair('FF',(1,0,1),rho=F(feature['rho_pair']),graph=feature)
        gf,_=graph_bounds(feature);fp=(2,1,0,4,3)
        maps=[]
        for reflection in (False,True):
            maps.append([[sum((gf[j][fp[a] if reflection else a]*pair.fd[i][a]
                               for a in range(5)),F(0))for j in range(5)]
                         for i in range(5)])
        self.clabels=list(combinations_with_replacement(range(6),n))
        ci={v:i for i,v in enumerate(self.clabels)}
        self.norm=[[F(0)]*self.N for _ in self.labels]
        self.cmat=[[F(0)]*self.N for _ in self.clabels]
        for column,label in enumerate(self.labels):
            multiplicity=orbit_size(label)
            for mapping in maps:
                for target,value in polynomial([mapping[i]for i in label]).items():
                    self.norm[self.index[target]][column]+=value*multiplicity/(2*orbit_size(target))
            for target,value in polynomial([pair.fc[i]for i in label]).items():
                self.cmat[ci[target]][column]=value*multiplicity
        self.sums=[]
        for k in range(n+1):
            terms=[]
            for j in range(n-k+1):
                label=(0,)*k+(1,)*j+(3,)*(n-k-j)
                terms.append((self.index[label],F(comb(n-k,j))))
            self.sums.append(terms)
        self.required={i for row in self.sums for i,c in row}
        self.gate_pairs=[(k,n-k)for k in range(n//2+1)]

    def certify(self,weights):
        weights=tuple(map(F,weights))
        assert len(weights)==self.N and min(weights)>=0
        assert all(weights[i]>0 for i in self.required)
        sums=[sum((coefficient/weights[i]for i,coefficient in row),F(0))
              for row in self.sums]
        slacks=[1-sums[k]*sums[l]for k,l in self.gate_pairs]
        assert min(slacks)>=0
        def dot(row):return sum((a*b for a,b in zip(row,weights)),F(0))
        kappa=max(map(dot,self.norm))
        mass=sum((abs(dot(row))for row in self.cmat),F(0))
        return dict(n=self.n,m=getattr(self,'m',0),Q=self.Q,labels=[serial_label(v)for v in self.labels],
                    weights=list(map(str,weights)),kappa=str(kappa),
                    invariant_kappa=str(kappa),mass=str(mass),
                    mask_slacks=list(map(str,slacks)),all_features_centered=True)

    def seed(self):
        from raw_envelopes import load,FROZEN
        env=load('quartic_seed',FROZEN/'tools/envelopes.py')
        k=env.sqrt_upper(F(2**self.n+1,4))
        lam=env.sqrt_upper(F(2**self.n,2**self.n+1))
        result=[]
        for label in self.labels:
            if any(i not in(0,1,3)for i in label):result.append(F(0))
            elif label==(1,)*self.n:result.append(k)
            elif label==(0,)*self.n or 0 not in label:result.append(2*k)
            else:result.append(2*k*lam)
        return result

    def optimize(self,expU='2.18',R='.00013',start=None):
        import numpy as np
        from scipy.optimize import minimize,LinearConstraint
        N=self.N;c=np.array(self.cmat,dtype=float);d=np.array(self.norm,dtype=float)
        weights=np.array(list(map(float,self.seed()))if start is None else
                         [float(F(v))for v in start])
        number=N+1+len(c)
        objective=np.r_[np.zeros(N),float(F(expU)),np.full(len(c),float(F(R)))]
        rows=[]
        for row in d:
            v=np.zeros(number);v[:N]=-row;v[N]=1;rows.append(v)
        for i,row in enumerate(c):
            for sign in(-1,1):
                v=np.zeros(number);v[:N]=sign*row;v[N+1+i]=1;rows.append(v)
        def values(x):
            return np.array([sum(float(coef)/x[i]for i,coef in row)for row in self.sums])
        def gate(x):
            v=values(x)
            return np.array([1-v[k]*v[l]for k,l in self.gate_pairs])
        def jac(x):
            v=values(x);out=np.zeros((len(self.gate_pairs),number))
            for row,(k,l)in enumerate(self.gate_pairs):
                for j,multiplier in ((k,v[l]),(l,v[k])):
                    for i,coef in self.sums[j]:out[row,i]+=multiplier*float(coef)/x[i]**2
            return out
        x=np.r_[weights,max(d@weights),np.abs(c@weights)]
        result=minimize(lambda v:objective@v,x,jac=lambda v:objective,method='SLSQP',
            bounds=[(1e-12 if i in self.required else 0,None)for i in range(N)]+
                   [(0,None)]*(number-N),
            constraints=[LinearConstraint(np.array(rows),0,np.inf),
                         dict(type='ineq',fun=gate,jac=jac)],
            options=dict(maxiter=1500,ftol=2e-12))
        weights=[F(max(0,round(float(v)*10**10)),10**10)for v in result.x[:N]]
        for i in self.required:weights[i]=max(weights[i],F(1,10**10))
        sums=[sum((coef/weights[i]for i,coef in row),F(0))for row in self.sums]
        from raw_envelopes import load,FROZEN
        env=load('quartic_round',FROZEN/'tools/envelopes.py')
        scale=max([F(1)]+[env.sqrt_upper(sums[k]*sums[l],10**20)
                           for k,l in self.gate_pairs])*(1+F(1,10**20))
        certificate=self.certify([v*scale for v in weights])
        seed=self.certify(self.seed())
        cost=lambda row:F(row['kappa'])*F(expU)+F(row['mass'])*F(R)
        return dict(status='PASS_SYMMETRIC_AUXILIARY_ENVELOPE',certificate=certificate,
                    seed=seed,objective=str(cost(certificate)),seed_objective=str(cost(seed)),
                    scipy=dict(success=bool(result.success),iterations=int(result.nit),
                               message=str(result.message),minimum_gate=float(min(gate(result.x)))))


@lru_cache(maxsize=8)
def fixed_envelope(n,Q):
    return SymmetricEnvelope(n,Q)


def recertify_quartic(Q,row):
    """Recheck the selected rational F4 witness without numerical libraries."""
    weights=row['weights']if isinstance(row,dict)else row
    return fixed_envelope(4,int(Q)).certify(weights)


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--Q',type=int,default=25874006)
    parser.add_argument('--degree',type=int,default=4)
    parser.add_argument('--expU',default='2.18')
    parser.add_argument('--R',default='.00013')
    parser.add_argument('--output',type=Path)
    args=parser.parse_args()
    envelope=SymmetricEnvelope(args.degree,args.Q)
    record=envelope.optimize(args.expU,args.R)
    output=args.output or Path(__file__).with_name(f'auxiliary_degree{args.degree}_Q{args.Q}.json')
    output.write_text(json.dumps(record,indent=2)+'\n')
    print(record['status'],record['scipy'])
    for name in('seed','certificate'):
        print(name,{key:float(F(record[name][key]))for key in('kappa','mass')})
    print('objective_gain',float(F(record['seed_objective'])-F(record['objective'])))
