#!/usr/bin/env python3
"""Common nonstar/collision Gram compression; all uniform bounds are exact."""
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
import json
import sys
sys.dont_write_bytecode=True
ROOT=Path(__file__).resolve().parents[3]
sys.path.insert(0,str(ROOT/'research/push_2026_10_24/local_law_audit'))
from check_pure_local import I,less,serial


def common_core(q,r):
    q,r=I.of(q),I.of(r)
    large=(r+q)/(1-q);small=q*(1+r)/((1-q)*(1-2*q))
    gram=1+2*small;gap=1-2*small
    root=(2/(1-q)).sqrt()
    av0=av3=2/(1-2*q)
    av5=(2+root+2*r*root)/(1-2*q)
    bv0=root;bv3=root*q/(1-2*q);bv5=root*r/(1-2*q)
    anorm=(av0*av0+av3*av3+av5*av5).sqrt()
    bnorm=(bv0*bv0+bv3*bv3+bv5*bv5).sqrt()
    nonstar_loss=2*root*r*(anorm+bnorm)/gap.sqrt()
    collision_loss=2*I.of(3).sqrt()*(2*large+small)*(gram/gap).sqrt()
    cross=(6+2*r)*q/((1-q)*(1-2*q))
    # Conditional star identities give S U1=qV2+O(qr), S V1=O(qr).
    rho=r*(1+q).sqrt()/(1-q)
    aw_error=((2+2/(1-q)+root)*r+rho+root*q)/(1-2*q)
    xi=r+q*(1+2*root*root/(1-2*q))+root*r*aw_error
    av1_error=((2+2/(1-q)+root)*r+rho+1+2*q/(1-q)+root*q)/(1-2*q)
    zeta=root*root*q*(1+r)/(1-2*q)+r*(1+root*av1_error)
    c0=2/(1-q)+cross
    polar=2*small
    xi_polar=xi+polar*(c0+1)
    zeta_polar=zeta+polar*c0
    polar_loss=I.of(3).sqrt()*polar*(gram.sqrt()+1)
    matrix_cap=F(2481194305,10**9)
    assert matrix_cap>2
    assert (matrix_cap-2)*matrix_cap-1>0
    assert (matrix_cap-2)*(matrix_cap*matrix_cap-1)-matrix_cap>0
    compression_error=3*xi_polar+2*zeta_polar
    diagonal=((c0+compression_error)**2+1).sqrt()+compression_error+polar_loss
    less(I.of(5).sqrt()*gram,diagonal)
    value=diagonal+nonstar_loss+collision_loss
    return dict(core_over_q=value,diagonal_over_q=diagonal,
                nonstar_compression_loss_over_q=nonstar_loss,
                collision_compression_loss_over_q=collision_loss,
                nonstar_U1_defect_over_q=xi,nonstar_V1_defect_over_q=zeta,
                polar_U1_defect_over_q=xi_polar,polar_V1_defect_over_q=zeta_polar,
                polar_collision_loss_over_q=polar_loss,
                star_edge_compression_error_over_q=compression_error,
                three_block_matrix_cap=matrix_cap,
                within_feature_gram=gram,within_feature_gap=gap,
                cross_feature_norm=2*large+small,
                A_overlap_over_q=(av0,av3,av5),B_overlap_over_q=(bv0,bv3,bv5))


def finite_overlaps(p):
    """Exact kernels of A* and B* on V0,U0,Z2, one basis input at a time."""
    chi=[0]+[1 if pow(t,(p-1)//2,p)==1 else -1 for t in range(1,p)]
    d=(p-1)//2;succ=[v for v in range(p)if chi[v]==1]
    for t in range(1,p):
        ss=chi[t]
        for target in range(p):
            values=[F(0)for _ in range(6)]
            for v in succ:
                for u in range(1,p):
                    if u==v:continue
                    aa=chi[(t-u)%p]*(1-chi[(t-v)%p]);bb=chi[(v-t)%p]
                    fs=(int(target==0),chi[u]*int(target==0),chi[(u-v)%p]*int(target==v))
                    for j in range(3):
                        values[j]+=F(aa*fs[j],d*(p-2))
                        values[3+j]+=F(bb*fs[j],d*(p-2))
            mean=F(1-ss,p-1);square=F(2)-F(2 if ss==1 else 4,p-1)
            a0=-F(1,p-2)*(ss*(1-mean)+mean-(1-F(1,d)if ss==1 else 1))
            b0=-F(1-ss,p-1)
            # Directed-pair conditional expectation and Paley arm.
            m=F(int(target in succ),d)
            b2=F(chi[(target-t)%p]*int(target in succ),d)
            a5=F(1+ss,p-2)*(m+b2)-F(p,d*(p-2))*int(ss==1 and target==t)
            expected=(a0*int(target==0),square/F(p-2)*int(target==0),a5,
                      b0*int(target==0),-b0/F(p-2)*int(target==0),b2/F(p-2))
            assert tuple(values)==expected,(p,t,target,values,expected)
    return dict(p=p,exact_six_overlap_kernels=True)


def finite_star_relations(p):
    chi=[0]+[1 if pow(t,(p-1)//2,p)==1 else -1 for t in range(1,p)]
    d=(p-1)//2;succ=[v for v in range(p)if chi[v]==1];q=F(1,p)
    for target in range(1,p):
        f=lambda x:int(x==target)-int(x==0)
        pf=sum(F(chi[u]*f(u),p)for u in range(p))
        W=lambda t:-sum(F(chi[u]*chi[(u-t)%p]*f(u),p)for u in range(p))
        for t in range(1,p):
            s=chi[t];m=F(1-s,p-1)
            b0=-m*f(0)
            b2=sum(F(chi[(v-t)%p]*f(v),d)for v in succ)
            mean=sum(F(f(v),d)for v in succ)
            diag=F(int(t in succ)*f(t),d)
            pft=sum(F(chi[(u-t)%p]*f(u),p)for u in range(p))
            a1=a4=b1=b4=F(0)
            for v in succ:
                for u in range(1,p):
                    if u==v:continue
                    a=chi[(t-u)%p]*(1-chi[(t-v)%p]);b=chi[(v-t)%p]
                    a1+=F(a*f(u),d*(p-2));a4+=F(a*chi[u]*f(u),d*(p-2))
                    b1+=F(b*f(u),d*(p-2));b4+=F(b*chi[u]*f(u),d*(p-2))
            assert a1==(-p*(1-m)*pft-s*(1-m)*f(0)+b2+mean-diag)/(p-2)
            assert a4==(p*(1-m)*W(t)+b2+mean-diag)/(p-2)
            assert b1==-(b0+b2)/(p-2)
            assert b4==(-p*m*pf-b2)/(p-2)
        for v in succ:
            bw=sum(F(chi[(v-t)%p],p)*W(t)for t in range(1,p))
            assert bw==-q*f(v)+q*pf-q*q*f(0)
    return dict(p=p,exact_nonstar_star_relations=True)


if __name__=='__main__':
    from collision_frame import collision_matrix
    C=collision_matrix();D=(0,3,5);E=(1,2,4)
    assert all(C[i,j]==0 for i in D for j in E)
    cd=C.extract(D,D);ce=C.extract(E,E)
    x=cd.charpoly().gen
    import sympy as sp
    assert sp.factor(cd.charpoly().as_expr())==x*(x*x+5)
    assert sp.factor(ce.charpoly().as_expr())==x*(x*x+3)
    endpoints=[]
    for X in(2**24,23726568,28215802,39903170,2**26):
        q=I.of(F(1,X));r=q.sqrt();value=common_core(q,r)
        endpoints.append(dict(X=X,**value))
    result=dict(status='PASS_COMMON_NONSTAR_COLLISION_COMPRESSION',
                endpoints=endpoints,finite=[finite_overlaps(p)for p in(7,11,19)],
                star_relations=[finite_star_relations(p)for p in(7,11,19)],
                script_sha256=sha256(Path(__file__).read_bytes()).hexdigest())
    Path(__file__).with_suffix('.json').write_text(json.dumps(serial(result),indent=2)+'\n')
    print(result['status'])
    for row in endpoints:print(row['X'],float(row['core_over_q'].hi))
