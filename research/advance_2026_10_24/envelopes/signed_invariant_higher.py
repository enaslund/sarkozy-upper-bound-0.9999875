#!/usr/bin/env python3
"""Higher masks with the actual aligned-F, mixed-E invariant averages.

E0 and E1 have different extra reflections in the fixed active-endpoint
charts: (0 2) and (0 1). The same physical reflection is applied to all
coordinates; this module never chooses independent root reflections.
"""
from fractions import Fraction as F
from itertools import product
from math import comb
import argparse,json
from pathlib import Path
from signed_higher import SignedEnvelope,load,OLD


class SignedInvariantEnvelope(SignedEnvelope):
    def __init__(self,n,m,Q,t):
        assert n>=1 and m>=1
        super().__init__(n,m,Q,t)
        self.aligned_fraction=F(1,2**(n-1))
        # The first array is symmetric separately in all F/E coordinates.
        # A physical E type word therefore enters only through its count.
        self.full_rows=[]
        for count in range(m+1):
            pairs=set()
            for lf in {v[0]for v in self.labels}:
                for le in product(range(3),repeat=m):
                    changed=tuple(((1,0,2)if j<count else(2,1,0))[v]
                                  for j,v in enumerate(le))
                    a=self.index[lf,tuple(sorted(le))]
                    b=self.index[lf,tuple(sorted(changed))]
                    pairs.add(tuple(sorted((a,b))))
            self.full_rows.append(sorted(pairs))

    def certify(self,weights):
        result=super().certify(weights);weights=list(map(F,weights))
        values=[sum((x*y for x,y in zip(row,weights)),F(0))for row in self.norm]
        caps=[max((values[a]+values[b])/2 for a,b in pairs)for pairs in self.full_rows]
        kh=F(result['kappa']);assert max(caps)<=kh
        assert caps==list(reversed(caps))
        aligned=sum((F(comb(self.m,k),2**self.m)*value for k,value in enumerate(caps)),F(0))
        kb=(1-self.aligned_fraction)*kh+self.aligned_fraction*aligned
        result.update(envelope_family='aligned-F-full-background',
            invariant_kappa=str(kb),aligned_F_fraction=str(self.aligned_fraction),
            extra_E_count_caps=list(map(str,caps)),aligned_invariant_cap=str(aligned),
            E_extra_permutations={'E0':[2,1,0],'E1':[1,0,2]})
        return result

    def optimize(self,expU,background,R):
        import cvxpy as cp
        import numpy as np
        d=np.array(self.norm,dtype=float);c=np.array(self.cmat,dtype=float)
        w=cp.Variable(self.N,nonneg=True);kh=cp.Variable(nonneg=True)
        kb=cp.Variable(self.m+1,nonneg=True);mass=cp.Variable(len(c),nonneg=True)
        constraints=[d@w<=kh,c@w<=mass,-c@w<=mass]
        for count,pairs in enumerate(self.full_rows):
            a=np.array([(d[i]+d[j])/2 for i,j in pairs])
            constraints.append(a@w<=kb[count])
        for k,l in self.gate_pairs:
            right=sum(float(coef)*cp.inv_pos(w[i])for i,coef in self.sums[l])
            if k==l:constraints.append(right<=1)
            else:
                tau=cp.Variable(nonneg=True)
                indices=[i for i,coef in self.sums[k]]
                vector=np.sqrt([float(coef)for i,coef in self.sums[k]])
                constraints.extend([cp.diag(w[indices])-tau*np.outer(vector,vector)>>0,right<=tau])
        r=float(self.aligned_fraction);e=float(F(expU));b=float(F(background))
        average=sum(float(F(comb(self.m,k),2**self.m))*kb[k]for k in range(self.m+1))
        objective=(e-r*b)*kh+r*b*average+float(F(R))*cp.sum(mass)
        problem=cp.Problem(cp.Minimize(objective),constraints)
        problem.solve(solver='CLARABEL',tol_gap_abs=1e-9,tol_feas=1e-9,tol_gap_rel=1e-9,max_iter=200)
        assert w.value is not None,problem.status
        weights=[F(max(0,round(float(v)*10**10)),10**10)for v in w.value]
        for i in self.required:weights[i]=max(weights[i],F(1,10**10))
        sums=[sum((coef/weights[i]for i,coef in row),F(0))for row in self.sums]
        env=load('advance_signed_invariant_round',OLD/'tools/envelopes.py')
        scale=max([F(1)]+[env.sqrt_upper(sums[k]*sums[l],10**20)for k,l in self.gate_pairs])
        row=self.certify([x*scale*(1+F(1,10**20))for x in weights])
        cost=F(expU)*F(row['kappa'])-F(background)*(F(row['kappa'])-F(row['invariant_kappa']))+F(R)*F(row['mass'])
        return dict(status='PASS_CONDITIONAL_ACTUAL_HIGHER_INVARIANT_ENVELOPE',
                    optimizer_status=problem.status,certificate=row,objective=str(cost))


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--bundle',type=Path,required=True);p.add_argument('--output',type=Path,required=True)
    a=p.parse_args();bundle=json.loads(a.bundle.read_text());state=bundle['context']
    from restoration import I
    from prime_envelope import exp
    beta=F(state['beta']);ledger=state['ledger']
    e=F(exp(I(ledger['U']['hi'])).hi)
    b=F(exp((I(ledger['U']['hi'])-I(ledger['S']['hi'])/4)/beta).hi)
    R=F(ledger['R']['hi']);evidence={}
    for key,old in list(bundle['general'].items()):
        n,m=old['n'],old['m']
        if not n or not m:continue
        model=SignedInvariantEnvelope(n,m,bundle['Q'],F(bundle['t']))
        found=model.optimize(e,b,R);row=found['certificate']
        oldcost=e*F(old['kappa'])-b*(F(old['kappa'])-F(old.get('invariant_kappa',old['kappa'])))+R*F(old['mass'])
        newcost=F(found['objective']);selected=newcost<oldcost
        if selected:bundle['general'][key]=row
        evidence[key]=dict(selected=selected,old_cost=str(oldcost),new_cost=str(newcost))
        Path(str(a.output.with_suffix(''))+'_'+key+'.json').write_text(json.dumps(found,indent=2)+'\n')
        print(key,selected,float(oldcost),float(newcost),flush=True)
    bundle['higher_invariant_discovery']=evidence
    a.output.write_text(json.dumps(bundle,indent=2)+'\n')
    print('PASS_CONDITIONAL_HIGHER_INVARIANT_BUNDLE',a.output,flush=True)
