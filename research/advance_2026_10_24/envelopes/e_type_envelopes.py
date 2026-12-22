#!/usr/bin/env python3
"""Positive E masks optimized for an actual physical E-type class.

The two type representations are sigma and ep*sigma*ep, ep=(12), in
the common active endpoint charts. Full S3 averaging is used only on
the fully invariant outside part. Generic outside uses common h5 only.
"""
from fractions import Fraction as F
from itertools import product,permutations,combinations_with_replacement
from math import comb
from pathlib import Path
import argparse,json,sys
sys.dont_write_bytecode=True
from envelope_domain import feature_bounds
from signed_higher import load,OLD


class ETypeEnvelope:
    def __init__(self,m,k,Q):
        assert m>=2 and m%2==0 and 0<=k<=m
        self.m=m;self.k=k;self.a=m-k;self.Q=int(Q)
        self.frame=F(feature_bounds(Q)['Gamma_E'])**m
        self.labels=list(product(range(self.a+1),range(k+1)))
        self.index={v:i for i,v in enumerate(self.labels)};self.N=len(self.labels)
        self.multiplicities=[comb(self.a,i)*comb(k,j)for i,j in self.labels]
        self.complements=[self.index[self.a-i,k-j]for i,j in self.labels]
        self.output=list(product(combinations_with_replacement(range(3),self.a),
                                 combinations_with_replacement(range(3),k)))
        ep=(0,2,1);group=list(permutations(range(3)))
        self.first=[];self.full=[]
        def index(f,e):
            return None if 2 in f or 2 in e else self.index[sum(f),sum(e)]
        for f,e in self.output:
            h=[F(0)]*self.N;b=[F(0)]*self.N
            for ff,ee in((f,e),(tuple(ep[x]for x in f),tuple(ep[x]for x in e))):
                j=index(ff,ee)
                if j is not None:h[j]+=F(1,2)
            for sigma in group:
                ff=tuple(sigma[x]for x in f)
                ee=tuple(ep[sigma[ep[x]]]for x in e)
                j=index(ff,ee)
                if j is not None:b[j]+=F(1,6)
            self.first.append(h);self.full.append(b)

    def certify(self,weights):
        weights=list(map(F,weights));assert len(weights)==self.N and min(weights)>0
        slacks=[weights[i]*weights[j]-1 for i,j in enumerate(self.complements)]
        assert min(slacks)>=0
        dot=lambda row:sum((x*y for x,y in zip(row,weights)),F(0))
        first=list(map(dot,self.first));full=list(map(dot,self.full))
        kh=self.frame*max(first);kb=min(kh,self.frame*max(full))
        mass=2**self.m*sum((w*n for w,n in zip(weights,self.multiplicities)),F(0))
        return dict(envelope_family='E-type-full-background',n=0,m=self.m,E1_count=self.k,Q=self.Q,
            labels=[list(v)for v in self.labels],weights=list(map(str,weights)),
            kappa=str(kh),invariant_kappa=str(kb),mass=str(mass),frame=str(self.frame),
            mask_slacks=list(map(str,slacks)),physical_class_weight=str(F(comb(self.m,self.k),2**self.m)),
            output_labels=[[list(a),list(b)]for a,b in self.output],
            first_reflection=list(map(str,first)),full_background=list(map(str,full)),
            all_features_centered=True)

    def optimize(self,e,b,R):
        import cvxpy as cp
        import numpy as np
        w=cp.Variable(self.N,nonneg=True);kh=cp.Variable(nonneg=True);kb=cp.Variable(nonneg=True)
        constraints=[np.array(self.first,dtype=float)@w<=kh,
                     np.array(self.full,dtype=float)@w<=kb]
        for i,j in enumerate(self.complements):
            if i<=j:constraints.append(cp.inv_pos(w[i])<=w[j])
        mass=2**self.m*np.array(self.multiplicities,dtype=float)@w
        objective=float(self.frame)*(float(F(e)-F(b))*kh+float(F(b))*kb)+float(F(R))*mass
        problem=cp.Problem(cp.Minimize(objective),constraints)
        problem.solve(solver='CLARABEL',tol_gap_abs=1e-11,tol_feas=1e-11,tol_gap_rel=1e-11,max_iter=300)
        assert w.value is not None,problem.status
        weights=[F(max(1,round(float(v)*10**12)),10**12)for v in w.value]
        env=load('advance_E_type_round',OLD/'tools/envelopes.py')
        factor=max([F(1)]+[env.sqrt_upper(1/(weights[i]*weights[j]),10**24)
                          for i,j in enumerate(self.complements)])
        row=self.certify([v*factor*(1+F(1,10**24))for v in weights])
        cost=F(row['kappa'])*F(e)-(F(row['kappa'])-F(row['invariant_kappa']))*F(b)+F(row['mass'])*F(R)
        return dict(status='PASS_EXACT_PHYSICAL_E_TYPE_ENVELOPE',certificate=row,
                    objective=str(cost),optimizer_status=problem.status)


def recertify(Q,row):
    return ETypeEnvelope(row['m'],row['E1_count'],Q).certify(row['weights'])


def aggregate(Q,classes):
    """Average type counts, pairing k and m-k by physical conjugacy.

    The aligned variance cap is deliberately separate from the uniform
    averaged cap. It is used only on the two fully aligned physical words
    and only with their selected-only (outside-mu) restoration.
    """
    rows=[recertify(Q,row)for row in classes]
    assert rows
    m=rows[0]['m'];assert m>=4 and m%2==0
    assert all(row['m']==m for row in rows)
    rows=sorted(rows,key=lambda row:row['E1_count'])
    assert [row['E1_count']for row in rows]==list(range(m//2+1))
    probabilities=[F(comb(m,k)*(1 if 2*k==m else 2),2**m)
                   for k in range(m//2+1)]
    assert sum(probabilities)==1
    result=dict(envelope_family='E-type-averaged-full-background',n=0,m=m,Q=int(Q),
                classes=rows,class_probabilities=list(map(str,probabilities)),
                variance_policy='aligned_selected_only_invariant',
                aligned_variance_kappa=rows[0]['invariant_kappa'])
    for key in('kappa','invariant_kappa','mass'):
        result[key]=str(sum((p*F(row[key])for p,row in zip(probabilities,rows)),F(0)))
    return result


def recertify_override(Q,name,row):
    if name in('cross','aligned'):
        assert row['m']==2 and row['E1_count']==(name=='cross')
        result=recertify(Q,row)
        if name=='aligned':
            assert row['variance_policy']=='selected_only_invariant'
            result['variance_policy']=row['variance_policy']
            result['variance_kappa']=result['invariant_kappa']
        return result
    assert name in('E4','E6')and row['m']==int(name[1:])
    assert row['envelope_family']=='E-type-averaged-full-background'
    return aggregate(Q,row['classes'])


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--m',type=int,required=True);p.add_argument('--k',type=int,required=True)
    p.add_argument('--Q',type=int,required=True);p.add_argument('--author',type=Path,required=True)
    p.add_argument('--output',type=Path,required=True);a=p.parse_args()
    report=json.loads(a.author.read_text());report=report.get('result',report);l=report['ledger']
    from restoration import I
    from prime_envelope import exp
    e=exp(I(l['U']['hi']));b=exp((I(l['U']['hi'])-I(l['S']['hi'])/4)/F(report['beta']))
    out=ETypeEnvelope(a.m,a.k,a.Q).optimize(str(e.hi),str(b.hi),l['R']['hi'])
    out['context']=dict(e=str(e.hi),background=str(b.hi),R=l['R']['hi'])
    a.output.write_text(json.dumps(out,indent=2)+'\n')
    print(out['status'],a.m,a.k,{k:float(F(out['certificate'][k]))for k in('kappa','invariant_kappa','mass')},flush=True)
