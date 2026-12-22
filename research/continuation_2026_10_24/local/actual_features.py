#!/usr/bin/env python3
"""Exact actual-pair identities and parameterized feature-frame gates."""
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
import json
import sys
sys.dont_write_bytecode=True
from raw_prices import I,less,serial,upper


def feature_bounds(Q):
    assert Q>=2**24
    q=I.of(F(1,Q));r=q.sqrt()
    e=2*q/((1-3*q)*(1-4*q))
    A=r*(1+q).sqrt()/(1-q)
    B=q/(1-q)*(1+4*q/((1-4*q)*(1-4*q))).sqrt()
    C=q/(1-3*q)+2*q*q/((1-3*q)*(1-6*q))+2*q*r/((1-6*q)*(1-2*q))
    D=(r+q+4*q*q/(1-4*q))/(1-6*q)
    # Coarse away-from-X2 and opposite-pair bounds are used only on
    # supports of at least two primes.  Their 2 E O bound is < q.
    E=(2*q*(1+A)/(1-3*q)+e)/(1-e).sqrt()
    O=((r*(1+q).sqrt()+2*q)/(1-3*q)+e)/(1-e).sqrt()
    less(O,F(1,2));less(2*(E/q)*O,1)
    rows=[A+B+C,2*B,A+B+C,C+D,C+D]
    row_cap=max(v.hi for v in rows)
    # Positive graph has a symmetric 3x3 Perron block
    # [A,C,sqrt(2)B; C,D,0; sqrt(2)B,0,0]. A Schur complement avoids
    # approximate eigenvalues.  All entries are rounded upward first.
    au,bu,cu,du=map(upper,(A,B,C,D))
    lo=max(au,du);hi=row_cap
    def gate(x):
        return x>du and x>0 and x-au-cu*cu/(x-du)-2*bu*bu/x>=0
    assert gate(hi)
    for _ in range(100):
        m=(lo+hi)/2
        if gate(m):hi=m
        else:lo=m
    graph_cap=upper(hi)
    assert gate(graph_cap)
    rho_pair=upper(B)
    gamma_E=1+F(1,Q-1)
    return dict(Q=Q,A=A,B=B,C=C,D=D,
                higher_support_gate=2*(E/q)*O,
                rho_pair=rho_pair,
                eta_pair=2*rho_pair/(1-rho_pair*rho_pair),
                Gamma_F_rows=1+upper(row_cap),Gamma_F=1+graph_cap,
                Gamma_E=gamma_E,raw_F_arm=F(1),raw_E_arm=F(1))


def finite_identity_checks():
    cases=[]
    for p in (19,23,31,43):
        chi=[0]+[1 if pow(x,(p-1)//2,p)==1 else -1 for x in range(1,p)]
        d=(p-1)//2;counts={};total=0
        for a in range(p):
            for b in range(p):
                for c in range(p):
                    if len({a,b,c})<3 or chi[(c-a)%p]!=1:continue
                    w=d-1-int(chi[(b-a)%p]==1)-int(chi[(c-b)%p]==1)
                    counts[b,c]=counts.get((b,c),0)+w;total+=w
        mu=F(2,p-4)
        for (a,b),w in counts.items():
            assert F(w,total)==(1-mu*chi[(b-a)%p])/F(p*(p-1))
        fun=lambda a:int(a==0)-int(a==1)
        P=lambda x:F(chi[-x%p]-chi[(1-x)%p],p)
        for y in range(p):
            for z in range(p):
                if y==z:continue
                s=chi[(z-y)%p];j=int(s==1)
                num=den=0
                for a in range(p):
                    if a in(y,z)or chi[(z-a)%p]!=1:continue
                    w=d-1-int(chi[(y-a)%p]==1)-j
                    num+=w*fun(a);den+=w
                W=-F(chi[-y%p]*chi[-z%p]-chi[(1-y)%p]*chi[(1-z)%p],p)
                expr=(-p*(p-5-s)*P(z)+p*P(y)+p*W
                      -(p-5)*fun(z)-(p-6)*(1+s)*fun(y))/F((p-3)*(p-4-2*s))
                assert F(num,den)==expr
        cases.append(dict(p=p,pair_marginal=True,pair_conditional=True))
    return cases


if __name__=='__main__':
    data=dict(status='PASS_EXACT_ACTUAL_FEATURE_IDENTITIES_AND_GATES',
              cases=[serial(feature_bounds(q))for q in (2**24,19951586,23726568,28215802,2**25,39903170,2**26)],
              finite_checks=finite_identity_checks(),
              script_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
              scope='Exact finite-field spot checks accompany, but do not replace, the uniform proofs in ACTUAL_PAIR_IDENTITIES.md.')
    Path(__file__).with_suffix('.json').write_text(json.dumps(data,indent=2)+'\n')
    print(data['status'])
    for row in data['cases']:
        print(row['Q'],row['rho_pair'],row['Gamma_F'],row['Gamma_E'])
