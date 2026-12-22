#!/usr/bin/env python3
"""Exact actual F star Gram and a monotone full-leading norm cap."""
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
import json
import sys
sys.dont_write_bytecode=True
from bundled_local import I,less,serial


def leading_bound(q):
    q=I.of(q);assert 0<q.lo<=q.hi<=F(1,2**24)
    root2=I.of(2).sqrt()
    # sqrt(2-q) <= sqrt2-q/(2sqrt2).  The displayed coefficient
    # is positive and increasing, unlike a subtraction of endpoint caps.
    return root2+(1-1/(2*root2))*q+q*q/(1-q)


def symbolic_gate():
    import sympy as s
    p=s.symbols('p',positive=True);q=1/p
    def mul(a,b):return(s.factor(a[0]*b[0]-q*a[1]*b[1]),
                        s.factor(a[0]*b[1]+a[1]*b[0]))
    def add(a,b):return(s.factor(a[0]+b[0]),s.factor(a[1]+b[1]))
    def neg(a):return(-a[0],-a[1])
    def adj(a):return(a[0],-a[1])
    def scale(c,a):return(s.factor(c*a[0]),s.factor(c*a[1]))
    a=1/(p-1);mu=2/(p-4);c=mu*p/(p-1);e=p/(p-1)
    t=(-a,-c);det=s.factor(1-mul(t,adj(t))[0])
    w=[(-q*a,mu*a),(-q*a,-mu*a)]
    v=[(-a,c),(-a,-e)]
    def solve(v):
        return[scale(1/det,add(v[0],neg(mul(t,v[1])))),
               scale(1/det,add(v[1],neg(mul(adj(t),v[0]))))]
    def dot(x,y):return add(mul(adj(x[0]),y[0]),mul(adj(x[1]),y[1]))
    proj=dot(w,solve(w))
    cross=add(((p+4)/(p*(p-1)*(p-4)),0),neg(dot(w,solve(v))))
    gram=add((c*q,a),cross)
    D=p**3-10*p**2+32*p-36
    beta=1/(p-1)-(p-6)**2*(p-2)/((p-4)*(p-1)*D)
    assert proj[1]==0
    assert s.factor(proj[0]-2*(p-4)/(p*(p-1)*D))==0
    assert s.factor(gram[1]-beta)==0
    numerator=p**4-15*p**3+86*p**2-224*p+216
    assert s.factor(beta-numerator/((p-4)*(p-1)*D))==0
    # For p>=16, D>p^2(p-10)>0 and the numerator is positive:
    # p^3(p-15)>0 and 86p^2-224p+216 has negative discriminant.
    assert 224**2-4*86*216<0
    return dict(projection_gram=str(proj[0]),actual_AstarV0=[str(x)for x in gram],
                beta_lower_nonnegative=True,beta_upper='1/(p-1)',
                full_leading_cap='sqrt(2)+(1-1/(2sqrt(2)))q+q^2/(1-q)')


def finite_gate(p):
    chi=[0]+[1 if pow(t,(p-1)//2,p)==1 else -1 for t in range(1,p)]
    d=(p-1)//2;den=F((p-1)*(p-3)*(p-4),4)
    for t in range(p):
        value=0
        for c in range(1,p):
            if chi[c]!=1:continue
            for b in range(1,p):
                if b==c:continue
                w=d-1-int(chi[b]==1)-int(chi[(c-b)%p]==1)
                value+=w*chi[(t-b)%p]*chi[(t-c)%p]
        expected=F(-2,p-4)if t==0 else-F(p-6,(p-1)*(p-4))
        assert F(value,den)==expected
    return dict(p=p,conditional_character_sum=True)


if __name__=='__main__':
    endpoints=[]
    for Q in(2**24,23726568,28215802,39903170,2**26):
        cap=leading_bound(F(1,Q));less(cap,I.of(2).sqrt()+F(1,Q))
        endpoints.append(dict(Q=Q,full_leading_over_r=cap))
    result=dict(status='PASS_EXACT_ACTUAL_LEADING_GRAM',symbolic=symbolic_gate(),
                finite=[finite_gate(p)for p in(7,11,19,23,31)],endpoints=endpoints,
                script_sha256=sha256(Path(__file__).read_bytes()).hexdigest())
    Path(__file__).with_suffix('.json').write_text(json.dumps(serial(result),indent=2)+'\n')
    print(result['status'])
    for row in endpoints:print(row['Q'],float(row['full_leading_over_r'].hi))
