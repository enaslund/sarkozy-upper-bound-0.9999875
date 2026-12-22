#!/usr/bin/env python3
"""Two F / two E positive singleton-block envelope.

The two F coordinates use (M3(R) plus R plus R) tensor squared;
the two E coordinates remain diagonal. No off-diagonal coefficient
connects a pure-pair feature with another feature in that coordinate.
The additional F permutation symmetry is an imposed restriction, not
an assumption about unrelated physical reflections.
"""
from fractions import Fraction as F
from itertools import product,combinations_with_replacement
from math import comb,ceil
from pathlib import Path
import argparse,json,sys
sys.dont_write_bytecode=True
from singleton_psd_pairs import SingletonPSD,zero,psd,realification
from signed_higher import polynomial,orbit_size


def plus(a,b):return [[x+y for x,y in zip(r,s)]for r,s in zip(a,b)]
def times(a,x):return [[x*v for v in r]for r in a]


class TwoFoldBlock:
    def __init__(self,Q,t):
        self.Q=int(Q);self.t=F(t);self.pair=SingletonPSD('FF',t,Q)
        from envelope_domain import feature_bounds
        features=feature_bounds(Q);rho=F(features['rho_pair'])
        self.eta=2*rho/(1-rho*rho)
        self.frame=F(features['Gamma_F'])**2*F(features['Gamma_E'])**2
        self.labels=self.pair.tuples;self.ix=self.pair.ix;self.size=25
        swap=[self.ix[b,a]for a,b in self.labels]
        remaining=set(range(len(self.pair.variables)));self.groups=[]
        while remaining:
            v=min(remaining);i,j=self.pair.variables[v]
            u=self.pair.index[tuple(sorted((swap[i],swap[j])))]
            group=tuple(sorted({u,v}));self.groups.append(group);remaining-=set(group)
        self.bases=[];self.aug=[];self.fc=[]
        for group in self.groups:
            base=zero(25)
            for v in group:base=plus(base,self.pair.bases[v])
            self.bases.append(base)
            augmented=base
            for axis in(0,1):
                updated=[row[:]for row in augmented]
                for i,x in enumerate(self.labels):
                    for j,y in enumerate(self.labels):
                        if x[axis]!=y[axis]or x[axis]<3 or not augmented[i][j]:continue
                        leaves=(1,2)if x[axis]==3 else(0,1)
                        for leaf in leaves:
                            a=list(x);b=list(y);a[axis]=b[axis]=leaf
                            updated[self.ix[tuple(a)]][self.ix[tuple(b)]]+=self.eta*augmented[i][j]
                augmented=updated
            self.aug.append(augmented)
            self.fc.append([sum((row[v]for v in group),F(0))for row in self.pair.cmat])
        self.words=list(combinations_with_replacement(range(3),2));self.wi={w:i for i,w in enumerate(self.words)}
        self.variables=list(product(range(len(self.words)),range(len(self.groups))))
        self.N=len(self.variables);self.fref=[self.ix[(2,1,0,4,3)[a],(2,1,0,4,3)[b]]for a,b in self.labels]
        self.eref=[self.wi[tuple(sorted((0,2,1)[v]for v in w))]for w in self.words]
        self.extra=[]
        for k in range(3):
            pairs=set()
            for word in product(range(3),repeat=2):
                image=tuple(((1,0,2)if j<k else(2,1,0))[v]for j,v in enumerate(word))
                pairs.add(tuple(sorted((self.wi[tuple(sorted(word))],self.wi[tuple(sorted(image))]))))
            self.extra.append(sorted(pairs))
        self.active=[(self.wi[(0,0)],self.wi[(1,1)]),(self.wi[(0,1)],self.wi[(0,1)])]
        self.cwords=list(combinations_with_replacement(range(4),2));ci={w:i for i,w in enumerate(self.cwords)}
        ec=((1,0,0,-1),(0,1,0,-1),(0,0,1,-1))
        self.cmat=[[F(0)]*self.N for _ in range(144*len(ci))]
        for col,(word,var)in enumerate(self.variables):
            ew=self.words[word];pol=polynomial([ec[v]for v in ew])
            for f,c in enumerate(self.fc[var]):
                if c:
                    for e,d in pol.items():self.cmat[f*len(ci)+ci[e]][col]+=c*d*orbit_size(ew)
        self.probabilities=[F(0)if 0 in w else F(1,2**(1+sum(v!=3 for v in w)))
                            for f in range(144)for w in self.cwords]

    def matrices(self,weights,bases=None):
        bases=self.bases if bases is None else bases
        out=[zero(25)for _ in self.words]
        for(word,var),w in zip(self.variables,map(F,weights)):
            if w:out[word]=plus(out[word],times(bases[var],w))
        return out

    def first(self,weights):
        aug=self.matrices(weights,self.aug)
        return [[[(a[i][j]+aug[self.eref[k]][self.fref[i]][self.fref[j]])/2
                   for j in range(25)]for i in range(25)]for k,a in enumerate(aug)]

    def gate(self,a,b,real,imag):
        r=[[*a[i],*real[i]]for i in range(25)]+[[*real[i],*b[i]]for i in range(25)]
        z=[[F(0)]*25+list(imag[i])for i in range(25)]+[list(imag[i])+[F(0)]*25 for i in range(25)]
        return psd(realification(r,z))

    def certify(self,weights,caps):
        weights=list(map(F,weights));assert len(weights)==self.N
        D=self.matrices(weights);assert all(psd(a)for a in D)
        assert all(self.gate(D[a],D[b],real,imag)for a,b in self.active for real,imag in self.pair.tensors)
        H=self.first(weights);kh=F(caps['first']);ks=list(map(F,caps['full']))
        norm=lambda a,k:psd([[F(i==j)*k-a[i][j]for j in range(25)]for i in range(25)])
        assert all(norm(a,kh)for a in H)
        for pairs,k in zip(self.extra,ks):assert all(norm(times(plus(H[a],H[b]),F(1,2)),k)for a,b in pairs)
        ks=[min(k,kh)for k in ks]
        kb=(kh+sum((F(comb(2,k),4)*v for k,v in enumerate(ks)),F(0)))/2
        coefficients=[sum((c*w for c,w in zip(row,weights)if c and w),F(0))for row in self.cmat]
        mass=sum(map(abs,coefficients),F(0));inv=sum((abs(c)*p for c,p in zip(coefficients,self.probabilities)),F(0))
        return dict(status='PASS_EXACT_TWO_FOLD_SINGLETON_BLOCK',envelope_family='two-fold-singleton-block-higher',
            n=2,m=2,Q=self.Q,t=str(self.t),F_groups=[list(v)for v in self.groups],
            F_pair_variables=[list(v)for v in self.pair.variables],E_words=[list(v)for v in self.words],
            variables=[list(v)for v in self.variables],weights=list(map(str,weights)),
            frame=str(self.frame),unframed_caps=dict(first=str(kh),full=list(map(str,ks))),
            kappa=str(self.frame*kh),invariant_kappa=str(self.frame*kb),mass=str(mass),
            one_cut_invariant_mass=str(inv),all_features_centered=True)

    def optimize(self,e,b,R,unit=0):
        import numpy as np
        import cvxpy as cp
        w=cp.Variable(self.N);kh=cp.Variable(nonneg=True);kb=cp.Variable(3,nonneg=True)
        masses=cp.Variable(len(self.cmat),nonneg=True)
        matrix=lambda bases,k:sum(w[k*len(self.groups)+j]*np.array(a,dtype=float)for j,a in enumerate(bases))
        D=[matrix(self.bases,k)for k in range(6)]
        constraints=[d>>0 for d in D]
        for a,c in self.active:
            for real,imag in self.pair.tensors:
                z=np.array(real,dtype=float)+1j*np.array(imag,dtype=float)
                constraints.append(cp.bmat([[D[a],z],[z,D[c]]])>>0)
        aug=[matrix(self.aug,k)for k in range(6)]
        H=[(a+aug[self.eref[k]][self.fref,:][:,self.fref])/2 for k,a in enumerate(aug)]
        constraints.extend(kh*np.eye(25)-a>>0 for a in H)
        for k,pairs in enumerate(self.extra):constraints.extend(kb[k]*np.eye(25)-(H[a]+H[c])/2>>0 for a,c in pairs)
        c=np.array(self.cmat,dtype=float);constraints.extend([c@w<=masses,-c@w<=masses])
        costs=np.array([float(F(R)-F(unit)*v)for v in self.probabilities]);assert min(costs)>=0
        invariant=(kh+sum(F(comb(2,k),4)*kb[k]for k in range(3)))/2
        objective=float(self.frame)*((float(F(e))-float(F(b)))*kh+float(F(b))*invariant)+costs@masses
        problem=cp.Problem(cp.Minimize(objective),constraints)
        problem.solve(solver='CLARABEL',tol_gap_abs=2e-8,tol_feas=2e-8,tol_gap_rel=2e-8,max_iter=150)
        assert w.value is not None,problem.status
        rounded=[F(round(float(v)*10**10),10**10)for v in w.value]
        bump=F(1,10**8)
        while True:
            weights=rounded[:]
            for col,(word,group)in enumerate(self.variables):
                i,j=self.pair.variables[self.groups[group][0]]
                if i==j:weights[col]+=bump
            D=self.matrices(weights)
            if all(psd(a)for a in D)and all(self.gate(D[a],D[c],real,imag)for a,c in self.active for real,imag in self.pair.tensors):break
            bump*=2;assert bump<F('.01')
        H=self.first(weights)
        def cap(matrices):
            value=max(float(np.linalg.eigvalsh(np.array(a,dtype=float))[-1])for a in matrices)
            return F(ceil((value+2e-8)*10**10),10**10)
        caps=dict(first=cap(H),full=[cap([times(plus(H[a],H[c]),F(1,2))for a,c in pairs])for pairs in self.extra])
        cert=self.certify(weights,caps)
        value=F(e)*F(cert['kappa'])-F(b)*(F(cert['kappa'])-F(cert['invariant_kappa']))+F(R)*F(cert['mass'])-F(unit)*F(cert['one_cut_invariant_mass'])
        return dict(status='PASS_EXACT_TWO_FOLD_SINGLETON_BLOCK',certificate=cert,
                    objective=str(value),optimizer_status=problem.status,rounding_bump=str(bump))


def recertify(Q,t,row):
    assert F(t)==F(row['t'])and row['n']==row['m']==2
    model=TwoFoldBlock(Q,t)
    assert row['F_groups']==[list(v)for v in model.groups]
    assert row['F_pair_variables']==[list(v)for v in model.pair.variables]
    if int(Q)==row['Q']:return model.certify(row['weights'],row['unframed_caps'])
    previous=TwoFoldBlock(row['Q'],t)
    before=previous.first(row['weights']);after=model.first(row['weights'])
    change=max(sum(abs(x-y)for x,y in zip(a,b))for A,B in zip(before,after)for a,b in zip(A,B))
    caps=dict(first=F(row['unframed_caps']['first'])+change,
              full=[F(v)+change for v in row['unframed_caps']['full']])
    return model.certify(row['weights'],caps)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--Q',type=int,required=True)
    p.add_argument('--t',required=True);p.add_argument('--author',type=Path,required=True)
    p.add_argument('--output',type=Path,required=True);a=p.parse_args()
    report=json.loads(a.author.read_text());report=report.get('result',report);l=report['ledger']
    from restoration import I
    from prime_envelope import exp
    e=F(exp(I(l['U']['hi'])).hi);b=F(exp((I(l['U']['hi'])-I(l['S']['hi'])/4)/F(report['beta'])).hi)
    unit=F(0)
    if report.get('invariant_single_error'):
        data=report['invariant_error'];unit=F(data['leading_coupons']['2,0']['lo'])/F(data['masses']['2,0']['one_cut_invariant_mass'])
    model=TwoFoldBlock(a.Q,a.t);print('BUILT',model.N,len(model.cmat),flush=True)
    result=model.optimize(e,b,l['R']['hi'],unit)
    result['context']=dict(e=str(e),background=str(b),R=l['R']['hi'],unit=str(unit))
    a.output.write_text(json.dumps(result,indent=2)+'\n')
    print(result['status'],{k:float(F(result['certificate'][k]))for k in('kappa','invariant_kappa','mass')},flush=True)
