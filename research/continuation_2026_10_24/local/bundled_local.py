#!/usr/bin/env python3
"""Pure F local bounds with a combined symmetric kernel/collision estimate.

The completed checkpoint is read only.  This file replaces one explicit
positive majorant in its proof and recomputes the dependent repair bounds.
See BUNDLED_COLLISIONS.md for the new estimate.
"""
from fractions import Fraction as F
from hashlib import sha256
from math import isqrt
from pathlib import Path
import json
import sys
sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
sys.path.insert(0,str(ROOT/'research/push_2026_10_24/local_law_audit'))
from check_pure_local import I,less,serial
from common_gram import common_core


def local(X):
    assert X>=2**24
    q=I.of(F(1,X));r=I.of(F(1,isqrt(X)))
    Z,h=(1-q)*(1-2*q),1-14*q
    eta0=2*q/((1-3*q)*(1-4*q));eta1=4*q/h
    theta=6*q*q/((1-4*q)*(1-5*q))
    rho=r*(1+q).sqrt()/(1-q)
    rhop=q*(1+rho)/(1-2*q)
    Gamma=1+rho+rhop
    old_over_r=(Gamma+(2/Z+36)*r)/h
    old_actual_over_r=(old_over_r+(eta0*eta0/q)*r)/(1-eta0)
    nc_over_r=(8+(18/Z+144)*r)/h
    # Both no-cross symmetric collision constants are absorbed. The
    # (1,1) arm is almost orthogonal to the positive swap sector.
    symmetric_core=(2/(1-q)+q*q/((1-q)*(1-2*q)**2)
                    +(2/Z)*(10*r+9*q)+144*q/(1-q))
    # Combine the nonstar T-T* and the (0,0) collision through two
    # nearly orthogonal conditional maps; see the cross-Gram proof.
    collision_frame=1+2*(r+q)/(1-q)+3*q*(1+r)/((1-q)*(1-2*q))
    common=common_core(q,r)
    skew_core=(common['core_over_q']+(2/Z)*(34*r+6*q)+288*q/(1-q))
    lead_over_r=((2+2*q*q/(1-2*q))/(1-q)).sqrt()+q/(1-q)
    sigma_over_q=symmetric_core/h+(theta/q)*nc_over_r*r
    alpha_res_over_q=skew_core/h+(theta/q)*nc_over_r*r
    raw_over_r=old_over_r+lead_over_r/h+(sigma_over_q+alpha_res_over_q)*r
    raw=raw_over_r*r
    rho_raw=(raw+eta1*eta1)/(1-eta1)
    kinv_over_q=(18/Z+144)/h
    rho_inv_over_q=(kinv_over_q+eta1*eta1/q)/(1-eta1)
    rho_inv=rho_inv_over_q*q
    eta_star_over_q=(eta0/q+eta1/q)/(1-eta1)
    ell_over_q=eta_star_over_q/(1-rho_inv)
    phi_over_q=eta_star_over_q+rho_inv_over_q*r*ell_over_q/(1-eta1).sqrt()
    crep_over_q=2*eta1*ell_over_q/(1-eta1).sqrt()+2*phi_over_q*raw
    symmetric_over_q=(sigma_over_q+crep_over_q)/(1-eta0)
    transport_over_q=(14/h+2*eta0/q+eta0*eta0/q)*lead_over_r*r/(1-eta0)
    remainder_over_q=(alpha_res_over_q+crep_over_q)/(1-eta0)+transport_over_q+12*r
    leading_actual_over_r=(1+eta0)*lead_over_r+12*q
    less(eta0,1);less(eta1,1);less(rho_inv,rho_raw);less(rho_raw,1)
    less(2*phi_over_q*q,1)
    less(0,14-123*q-420*q*q*q)
    return dict(X=X,q=q,r=r,eta0=eta0,eta1=eta1,
                rho_raw=rho_raw,rho_inv=rho_inv,
                repair_multiplier_error=2*phi_over_q*q,
                repair_over_q=crep_over_q,
                centered_difference_residual_over_q=sigma_over_q+alpha_res_over_q,
                symmetric_over_q=symmetric_over_q,
                skew_remainder_over_q=remainder_over_q,
                old_actual_over_r=old_actual_over_r,
                leading_actual_over_r=leading_actual_over_r,
                symmetric_combined_core_over_q=symmetric_core,
                skew_combined_core_over_q=skew_core,
                collision_feature_frame=collision_frame,
                common_gram=common)


def exact_conditional_gate(p):
    """Independent integer Gram and conditional character-count checks."""
    chi=[0]+[1 if pow(t,(p-1)//2,p)==1 else -1 for t in range(1,p)]
    successors=[v for v in range(p)if chi[v]==1]
    d=(p-1)//2
    for t in range(1,p):
        value=sum((1-chi[(t-v)%p])**2 for v in successors)
        expected=2*d-(1 if chi[t]==1 else 2)
        assert value==expected
        assert value<=p-2
        # Exact antisymmetric part of A*V, with a=0 by translation.
        for u in range(p):
            k0=(sum(chi[(t-u)%p]*chi[-u%p]*(1-chi[(t-v)%p])
                    for v in successors if v!=u)if u else 0)
            kt=(sum(chi[-u%p]*chi[(t-u)%p]*(1-chi[-v%p])
                    for v in range(p)if chi[(v-t)%p]==1 and v!=u)if u!=t else 0)
            assert k0-kt==chi[t]*chi[-u%p]*chi[(t-u)%p]
    columns=range(1,p)
    rows=[[chi[(t-u)%p]*(1-chi[(t-v)%p])for t in columns]
          for v in successors for u in range(1,p)if u!=v]
    brow=[[chi[(v-t)%p]for t in columns]
          for v in successors for u in range(1,p)if u!=v]
    for it,t in enumerate(columns):
        for js,s in enumerate(columns):
            direct=sum(a[it]*b[js]for a,b in zip(rows,brow))
            reduced=sum(((1-chi[t])*(1-chi[(t-v)%p])-(t==v))*chi[(v-s)%p]
                        for v in successors)
            assert direct==reduced
    n=p-1
    M=[[F((p*(p-2)if i==j else 0)-sum(row[i]*row[j]for row in rows))
        for j in range(n)]for i in range(n)]
    # Exact LDL elimination proves the claimed operator bound at these
    # small examples; the written Paley proof covers every admissible p.
    pivots=[]
    for k in range(n):
        pivot=M[k][k]
        assert pivot>=0
        if not pivot:
            assert all(M[j][k]==0 for j in range(k+1,n))
            continue
        pivots.append(pivot)
        for i in range(k+1,n):
            for j in range(i,n):
                M[i][j]-=M[i][k]*M[j][k]/pivot
                M[j][i]=M[i][j]
    return dict(p=p,integer_gram_psd=True,positive_pivots=len(pivots))


if __name__=='__main__':
    endpoints=[local(X)for X in (2**24,19951586,28215802,33554432,39903170,2**26)]
    for v in endpoints:
        less(v['symmetric_over_q'],'2.013')
    out=dict(status='PASS_BUNDLED_SYMMETRIC_LOCAL',endpoints=endpoints,
             exact_finite_gates=[exact_conditional_gate(p)for p in (7,11,19,23,31)],
             script_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
             scope='Analytic combined symmetric estimate and dependent prime repairs; block higher-support symmetric price is handled separately.')
    Path(__file__).with_suffix('.json').write_text(json.dumps(serial(out),indent=2)+'\n')
    print(out['status'])
    for row in endpoints:print(row['X'],float(row['symmetric_over_q'].hi),float(row['skew_remainder_over_q'].hi))
