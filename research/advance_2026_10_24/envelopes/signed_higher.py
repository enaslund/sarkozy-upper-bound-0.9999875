#!/usr/bin/env python3
"""All complementary-mask envelopes for arbitrary three-arm F stars.

The exact checker implements the existing operator-valued mask lemma;
new arm norms change only its positive reciprocal sums. The physical
feature maps and signed positive-coupling expansion are unchanged.
Numerical optimization selects rational witnesses, then certify checks
them afresh. Local signed-law validity remains an explicit prerequisite.
"""
from fractions import Fraction as F
from itertools import combinations_with_replacement,product
from math import factorial
from pathlib import Path
import argparse
import json
import sys
sys.dont_write_bytecode=True
ROOT=Path(__file__).resolve().parents[3]
FROZEN=ROOT/'research/continuation_2026_10_24'
sys.path[:0]=[str(FROZEN/'envelopes')]
from auxiliary_quartic import polynomial,orbit_size,serial_label
from three_arm_pairs import Pair
from weighted_frames import graph_bounds
from envelope_domain import feature_bounds
from raw_envelopes import load,FROZEN as OLD


class SignedEnvelope:
    def __init__(self,n,m,Q,t):
        assert n>=0 and m>=0 and 2<=n+m<=8 and (n+m)%2==0
        self.n=n;self.m=m;self.Q=int(Q);self.t=F(t)
        assert 0<=self.t<=1
        self.alpha={1:F(1),2:self.t,3:1-self.t}
        self.alpha={i:v for i,v in self.alpha.items()if v}
        fl=list(combinations_with_replacement(range(5),n))
        el=list(combinations_with_replacement(range(3),m))
        self.labels=list(product(fl,el));self.N=len(self.labels)
        self.index={label:i for i,label in enumerate(self.labels)}
        feature=feature_bounds(Q)
        pair=Pair('FF',(1,self.t,1-self.t),rho=F(feature['rho_pair']),graph=feature)
        gf,ge=graph_bounds(feature);fp=(2,1,0,4,3);ep=(0,2,1)
        emap=((1,0,0,-1),(0,1,0,-1),(0,0,1,-1))
        self.clabels=list(product(combinations_with_replacement(range(6),n),
                                  combinations_with_replacement(range(4),m)))
        ci={v:i for i,v in enumerate(self.clabels)}
        self.norm=[[F(0)]*self.N for _ in self.labels]
        self.cmat=[[F(0)]*self.N for _ in self.clabels]
        fm=[];ee=[]
        for reflection in(False,True):
            fm.append([[sum((gf[j][fp[a]if reflection else a]*pair.fd[i][a]
                             for a in range(5)),F(0))for j in range(5)]for i in range(5)])
            ee.append([[ge[j][ep[i]if reflection else i]for j in range(3)]for i in range(3)])
        for column,(lf,le)in enumerate(self.labels):
            mult=orbit_size(lf)*orbit_size(le)
            for fr,er in zip(fm,ee):
                pf=polynomial([fr[i]for i in lf]);pe=polynomial([er[i]for i in le])
                for (of,cf),(oe,ce)in product(pf.items(),pe.items()):
                    self.norm[self.index[of,oe]][column]+=cf*ce*mult/(2*orbit_size(of)*orbit_size(oe))
            pf=polynomial([pair.fc[i]for i in lf]);pe=polynomial([emap[i]for i in le])
            for (of,cf),(oe,ce)in product(pf.items(),pe.items()):
                self.cmat[ci[of,oe]][column]=cf*ce*mult
        masks=list(product(range(n+1),range(m+1)))
        mi={v:i for i,v in enumerate(masks)};self.sums=[]
        for k,l in masks:
            terms=[]
            for leaves in combinations_with_replacement(self.alpha,n-k):
                coefficient=F(orbit_size(leaves))
                for i in leaves:coefficient*=self.alpha[i]**2
                label=((0,)*k+leaves,(0,)*l+(1,)*(m-l))
                terms.append((self.index[label],coefficient))
            self.sums.append(terms)
        self.gate_pairs=[(mi[k,l],mi[n-k,m-l])for k,l in masks
                         if mi[k,l]<=mi[n-k,m-l]]
        self.required={i for row in self.sums for i,c in row}

    def certify(self,weights):
        weights=tuple(map(F,weights))
        assert len(weights)==self.N and min(weights)>=0
        assert all(weights[i]>0 for i in self.required)
        sums=[sum((coefficient/weights[i]for i,coefficient in row),F(0))for row in self.sums]
        slacks=[1-sums[k]*sums[l]for k,l in self.gate_pairs];assert min(slacks)>=0
        def dot(row):return sum((a*b for a,b in zip(row,weights)),F(0))
        kappa=max(map(dot,self.norm));mass=sum((abs(dot(row))for row in self.cmat),F(0))
        return dict(n=self.n,m=self.m,Q=self.Q,t=str(self.t),
                    labels=[serial_label(v)for v in self.labels],weights=list(map(str,weights)),
                    kappa=str(kappa),invariant_kappa=str(kappa),mass=str(mass),
                    mask_slacks=list(map(str,slacks)),all_features_centered=True)

    def optimize(self,expU,R,solver='CLARABEL'):
        import numpy as np
        import cvxpy as cp
        N=self.N;d=np.array(self.norm,dtype=float);c=np.array(self.cmat,dtype=float)
        w=cp.Variable(N,nonneg=True);kh=cp.Variable(nonneg=True)
        mass=cp.Variable(len(c),nonneg=True)
        constraints=[d@w<=kh,c@w<=mass,-c@w<=mass]
        for k,l in self.gate_pairs:
            right=sum(float(coef)*cp.inv_pos(w[i])for i,coef in self.sums[l])
            if k==l:constraints.append(right<=1)
            else:
                tau=cp.Variable(nonneg=True)
                indices=[i for i,coef in self.sums[k]]
                vector=np.sqrt([float(coef)for i,coef in self.sums[k]])
                constraints.extend([cp.diag(w[indices])-tau*np.outer(vector,vector)>>0,
                                    right<=tau])
        problem=cp.Problem(cp.Minimize(float(F(expU))*kh+float(F(R))*cp.sum(mass)),constraints)
        problem.solve(solver=solver,tol_gap_abs=1e-9,tol_feas=1e-9,tol_gap_rel=1e-9,max_iter=200)
        assert w.value is not None,problem.status
        weights=[F(max(0,round(float(v)*10**10)),10**10)for v in w.value]
        for i in self.required:weights[i]=max(weights[i],F(1,10**10))
        sums=[sum((coef/weights[i]for i,coef in row),F(0))for row in self.sums]
        env=load('advance_signed_round',OLD/'tools/envelopes.py')
        scale=max([F(1)]+[env.sqrt_upper(sums[k]*sums[l],10**20)for k,l in self.gate_pairs])
        certificate=self.certify([v*scale*(1+F(1,10**20))for v in weights])
        return dict(status='PASS_CONDITIONAL_SIGNED_HIGHER_ENVELOPE',certificate=certificate,
                    optimizer_status=problem.status,
                    objective=str(F(expU)*F(certificate['kappa'])+F(R)*F(certificate['mass'])))


if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('--n',type=int,required=True)
    parser.add_argument('--m',type=int,required=True);parser.add_argument('--t',required=True)
    parser.add_argument('--Q',type=int,default=25429506)
    parser.add_argument('--output',type=Path,required=True);args=parser.parse_args()
    from restoration import I
    from prime_envelope import exp
    author=json.loads((FROZEN/'artifacts/author.json').read_text());ledger=author['ledger']
    envelope=SignedEnvelope(args.n,args.m,args.Q,args.t)
    print('BUILT',args.n,args.m,envelope.N,len(envelope.cmat),flush=True)
    row=envelope.optimize(str(exp(I(F(ledger['U']['hi']))).hi),ledger['R']['hi'])
    args.output.write_text(json.dumps(row,indent=2)+'\n')
    print(row['status'],row['optimizer_status'],
          {k:float(F(row['certificate'][k]))for k in ('kappa','mass')},flush=True)
