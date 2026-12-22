#!/usr/bin/env python3
"""One F and odd E degree: singleton PSD blocks on each E diagonal word.

Finite discovery and rational certification. The F coefficient algebra
is M_3(R) plus the two scalar pure-pair principal blocks, exactly as in
the reviewed pair family. Every E coordinate remains diagonal.
"""
from fractions import Fraction as F
from itertools import combinations_with_replacement,product
from math import comb,ceil
from pathlib import Path
import argparse,json,sys
sys.dont_write_bytecode=True
from envelope_domain import feature_bounds
from singleton_psd_pairs import zero,psd,realification
from signed_higher import polynomial,orbit_size


def scale(a,c):return [[c*v for v in r]for r in a]
def add(a,b):return [[x+y for x,y in zip(r,s)]for r,s in zip(a,b)]


class SingletonBlockHigher:
    def __init__(self,m,Q,t):
        assert m in(1,3,5,7)
        self.m=m;self.n=1;self.Q=int(Q);self.t=F(t);assert 0<=self.t<=1
        self.feature=feature_bounds(Q)
        self.rho=F(self.feature['rho_pair']);self.eta=2*self.rho/(1-self.rho**2)
        self.frame=F(self.feature['Gamma_F'])*F(self.feature['Gamma_E'])**m
        self.words=list(combinations_with_replacement(range(3),m))
        self.index={v:i for i,v in enumerate(self.words)}
        self.fvars=[(i,j)for i in range(3)for j in range(i,3)]+[(3,3),(4,4)]
        self.variables=list(product(range(len(self.words)),range(len(self.fvars))))
        self.N=len(self.variables)
        self.cwords=list(combinations_with_replacement(range(4),m))
        ci={v:i for i,v in enumerate(self.cwords)}
        self.cmat=[[F(0)]*self.N for _ in range(12*len(ci))]
        self.probabilities=[F(0)if 0 in v else F(1,2**sum(x!=3 for x in v))
                            for a in range(12)for v in self.cwords]
        ec=((1,0,0,-1),(0,1,0,-1),(0,0,1,-1))
        def fc(i,j):
            if i<3 and j<3:return {3*i+j:F(1),11:F(-1)}
            assert i==j and i in(3,4)
            a,b=(1,2)if i==3 else(0,1)
            return {9 if i==3 else 10:F(1),3*a+a:-1/(1+self.rho),
                    3*b+b:-1/(1+self.rho),11:(1-self.rho)/(1+self.rho)}
        for col,(word,variable)in enumerate(self.variables):
            i,j=self.fvars[variable];e=self.words[word]
            for a,b in((i,j),)if i==j else((i,j),(j,i)):
                for f,c in fc(a,b).items():
                    for v,d in polynomial([ec[k]for k in e]).items():
                        self.cmat[f*len(ci)+ci[v]][col]+=c*d*orbit_size(e)
        self.ep=(0,2,1);self.fp=(2,1,0,4,3)
        self.reflected=[self.index[tuple(sorted(self.ep[x]for x in v))]for v in self.words]
        self.extra_pairs=[]
        for count in range(m+1):
            pairs=set()
            for word in product(range(3),repeat=m):
                changed=tuple(((1,0,2)if j<count else(2,1,0))[v]
                              for j,v in enumerate(word))
                pairs.add(tuple(sorted((self.index[tuple(sorted(word))],
                                        self.index[tuple(sorted(changed))]))))
            self.extra_pairs.append(sorted(pairs))
        self.active_pairs=[(self.index[(0,)*k+(1,)*(m-k)],
                            self.index[(0,)*(m-k)+(1,)*k])for k in range(m//2+1)]
        fi=zero(5);fr=zero(5)
        fi[0][1]=fi[1][0]=1;fi[0][2]=fi[2][0]=self.t
        fr[3][0]=1-self.t;fr[0][3]=self.t-1
        self.Hreal=fi;self.Himag=fr

    def matrices(self,weights):
        out=[zero(5)for _ in self.words]
        for(word,variable),w in zip(self.variables,map(F,weights)):
            i,j=self.fvars[variable];out[word][i][j]=out[word][j][i]=w
        return out

    def first(self,matrices):
        aug=[]
        for a in matrices:
            b=[r[:]for r in a]
            b[1][1]+=self.eta*a[3][3];b[2][2]+=self.eta*a[3][3]
            b[0][0]+=self.eta*a[4][4];b[1][1]+=self.eta*a[4][4]
            aug.append(b)
        return [[[(a[i][j]+aug[self.reflected[k]][self.fp[i]][self.fp[j]])/2
                   for j in range(5)]for i in range(5)]for k,a in enumerate(aug)]

    def mask_gate(self,a,b):
        real=[[*a[i],*self.Hreal[i]]for i in range(5)]+[
              [*self.Hreal[i],*b[i]]for i in range(5)]
        imag=[[F(0)]*5+list(self.Himag[i])for i in range(5)]+[
              list(self.Himag[i])+[F(0)]*5 for i in range(5)]
        return psd(realification(real,imag))

    def certify(self,weights,caps):
        weights=list(map(F,weights));assert len(weights)==self.N
        matrices=self.matrices(weights)
        assert all(psd(a)for a in matrices)
        assert all(self.mask_gate(matrices[a],matrices[b])for a,b in self.active_pairs)
        first=self.first(matrices);kh=F(caps['first']);full=list(map(F,caps['full']))
        assert len(full)==self.m+1
        def norm_gate(a,k):return psd([[F(i==j)*k-a[i][j]for j in range(5)]for i in range(5)])
        assert all(norm_gate(a,kh)for a in first)
        for pairs,k in zip(self.extra_pairs,full):
            assert all(norm_gate(scale(add(first[a],first[b]),F(1,2)),k)for a,b in pairs)
        # Either cap is valid on the invariant subpart.
        full=[min(k,kh)for k in full]
        kb=sum((F(comb(self.m,k),2**self.m)*v for k,v in enumerate(full)),F(0))
        coefficients=[sum((a*b for a,b in zip(row,weights)),F(0))for row in self.cmat]
        mass=sum(map(abs,coefficients),F(0))
        inv=sum((abs(c)*p for c,p in zip(coefficients,self.probabilities)),F(0))
        assert 0<=inv<=mass
        return dict(envelope_family='singleton-block-higher',n=1,m=self.m,Q=self.Q,t=str(self.t),
            variables=[list(v)for v in self.variables],E_words=[list(v)for v in self.words],
            F_variables=[list(v)for v in self.fvars],weights=list(map(str,weights)),
            kappa=str(self.frame*kh),invariant_kappa=str(self.frame*kb),mass=str(mass),
            one_cut_invariant_mass=str(inv),frame=str(self.frame),
            unframed_caps=dict(first=str(kh),full=list(map(str,full))),
            all_features_centered=True,mask_pairs=[list(v)for v in self.active_pairs])

    def optimize(self,e,b,R,unit=0):
        import numpy as np
        import cvxpy as cp
        w=cp.Variable(self.N);kh=cp.Variable(nonneg=True);kb=cp.Variable(self.m+1,nonneg=True)
        masses=cp.Variable(len(self.cmat),nonneg=True)
        d=[]
        for word in range(len(self.words)):
            a=[[0 for j in range(5)]for i in range(5)]
            for var,(i,j)in enumerate(self.fvars):a[i][j]=a[j][i]=w[word*len(self.fvars)+var]
            d.append(cp.bmat(a))
        constraints=[a>>0 for a in d]
        hr=np.array(self.Hreal,dtype=float);hi=np.array(self.Himag,dtype=float)
        for a,bword in self.active_pairs:
            real=cp.bmat([[d[a],hr],[hr,d[bword]]]);imag=np.block([[np.zeros((5,5)),hi],[hi,np.zeros((5,5))]])
            constraints.append(cp.bmat([[real,-imag],[imag,real]])>>0)
        aug=[]
        for a in d:
            diagonal=cp.hstack([a[4,4],a[3,3]+a[4,4],a[3,3],0,0])
            aug.append(a+float(self.eta)*cp.diag(diagonal))
        first=[(a+aug[self.reflected[k]][list(self.fp),:][:,list(self.fp)])/2 for k,a in enumerate(aug)]
        constraints.extend(kh*np.eye(5)-a>>0 for a in first)
        for count,pairs in enumerate(self.extra_pairs):
            constraints.extend(kb[count]*np.eye(5)-(first[a]+first[c])/2>>0 for a,c in pairs)
        c=np.array(self.cmat,dtype=float);constraints.extend([c@w<=masses,-c@w<=masses])
        coefficients=np.array([float(F(R)-F(unit)*p)for p in self.probabilities]);assert min(coefficients)>=0
        bgmean=sum(float(F(comb(self.m,k),2**self.m))*kb[k]for k in range(self.m+1))
        objective=float(self.frame)*(float(F(e)-F(b))*kh+float(F(b))*bgmean)+coefficients@masses
        problem=cp.Problem(cp.Minimize(objective),constraints)
        problem.solve(solver='CLARABEL',tol_gap_abs=1e-9,tol_feas=1e-9,tol_gap_rel=1e-9,max_iter=200)
        assert w.value is not None,problem.status
        rounded=[F(round(float(v)*10**10),10**10)for v in w.value]
        bump=F(1,10**10)
        while True:
            weights=rounded[:]
            for col,(word,var)in enumerate(self.variables):
                if self.fvars[var][0]==self.fvars[var][1]:weights[col]+=bump
            mats=self.matrices(weights)
            if all(psd(a)for a in mats)and all(self.mask_gate(mats[a],mats[c])for a,c in self.active_pairs):break
            bump*=2;assert bump<F('.001')
        first=self.first(mats)
        def bound(matrices):
            largest=max(float(np.linalg.eigvalsh(np.array(a,dtype=float))[-1])for a in matrices)
            return F(ceil((largest+1e-9)*10**12),10**12)
        caps=dict(first=bound(first),full=[bound([scale(add(first[a],first[c]),F(1,2))
                      for a,c in pairs])for pairs in self.extra_pairs])
        certificate=self.certify(weights,caps)
        cost=(F(e)*F(certificate['kappa'])-F(b)*(F(certificate['kappa'])-F(certificate['invariant_kappa']))+
              F(R)*F(certificate['mass'])-F(unit)*F(certificate['one_cut_invariant_mass']))
        return dict(status='PASS_EXACT_SINGLETON_BLOCK_HIGHER',certificate=certificate,
                    objective=str(cost),optimizer_status=problem.status,rounding_bump=str(bump))


def recertify(Q,t,row):
    assert F(t)==F(row['t'])and row['n']==1
    model=SingletonBlockHigher(int(row['m']),int(Q),t)
    weights=list(map(F,row['weights']));matrices=model.matrices(weights)
    old=feature_bounds(int(row['Q']));oldrho=F(old['rho_pair'])
    oldeta=2*oldrho/(1-oldrho**2)
    # The augmentation changes only positive singleton diagonals. Its
    # operator norm is at most this absolute diagonal bound; convex
    # physical averages do not increase it.
    change=abs(model.eta-oldeta)*max(a[3][3]+a[4][4]for a in matrices)
    caps=dict(first=F(row['unframed_caps']['first'])+change,
              full=[F(v)+change for v in row['unframed_caps']['full']])
    return model.certify(weights,caps)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--m',type=int,default=3);p.add_argument('--Q',type=int,required=True)
    p.add_argument('--t',required=True);p.add_argument('--author',type=Path,required=True)
    p.add_argument('--output',type=Path,required=True);a=p.parse_args()
    report=json.loads(a.author.read_text());report=report.get('result',report);l=report['ledger']
    from restoration import I
    from prime_envelope import exp
    e=exp(I(l['U']['hi']));bg=exp((I(l['U']['hi'])-I(l['S']['hi'])/4)/F(report['beta']))
    unit=report.get('invariant_error_coupon',{}).get('unit_coupon',{}).get('lo','0')
    if report.get('invariant_single_error')and'invariant_error'in report:
        data=report['invariant_error']
        unit=str(F(data['leading_coupons']['2,0']['lo'])/
                 F(data['masses']['2,0']['one_cut_invariant_mass']))
    model=SingletonBlockHigher(a.m,a.Q,a.t)
    print('BUILT',a.m,model.N,len(model.cmat),flush=True)
    out=model.optimize(str(e.hi),str(bg.hi),l['R']['hi'],unit)
    out['context']=dict(e=str(e.hi),background=str(bg.hi),R=l['R']['hi'],unit=unit)
    a.output.write_text(json.dumps(out,indent=2)+'\n')
    print(out['status'],{k:float(F(out['certificate'][k]))for k in('kappa','invariant_kappa','mass')},flush=True)
