#!/usr/bin/env python3
"""Independent positive-series integration of item06's local block charge.

This uses a geometric denominator expansion with a positive remainder,
not item06's logarithmic cell quadrature or numerical code. Local polynomial
coefficients and the BMOR theorem remain mathematical inputs.
"""
from fractions import Fraction as F
from math import factorial,isqrt
from pathlib import Path
from decimal import Decimal,localcontext
import argparse,hashlib,json

S=10**80

def down(x):return F((x.numerator*S)//x.denominator,S)
def up(x):return -down(-x)
def exp_interval(x):
    if x<0:
        lo,hi=exp_interval(-x)
        return down(1/hi),up(1/lo)
    shifts=0
    while x>1:x/=2;shifts+=1
    v=sum((x**j/F(factorial(j)) for j in range(65)),F(0))
    tail=x**65/F(factorial(65))/(1-x/66)
    lo,hi=down(v),up(v+tail)
    for _ in range(shifts):lo,hi=down(lo*lo),up(hi*hi)
    return lo,hi

def show(x):
    with localcontext() as ctx:
        ctx.prec=40
        return str(Decimal(x.numerator)/Decimal(x.denominator))

LN2LO=2*sum((F(1,(2*j+1)*3**(2*j+1)) for j in range(180)),F(0))
LN2HI=LN2LO+F(2,361*3**361)/(1-F(1,9))


def positive_integral_upper(X,Y,L,s,m=10):
    bx,by=X.bit_length()-1,Y.bit_length()-1
    assert X==2**bx and Y==2**by and X<Y
    k=s-1;A=L-bx*LN2HI;H=(by-bx)*LN2HI
    assert k>0 and A-H>1/s
    # Exact truncated exponential moments at a rational upper endpoint H.
    exphi=exp_interval(k*H)[1]
    small_exp_lower=1/exphi
    poly=F(0);total=F(0)
    for j in range(m):
        poly+=(k*H)**j/F(factorial(j))
        moment=F(factorial(j),1)/k**(j+1)*(1-small_exp_lower*poly)
        assert moment>=0
        total+=moment/A**(j+1)
    # Integral of w^m exp(-k*w) over [0,H] is at most its full gamma integral.
    total+=F(factorial(m),1)/(k**(m+1)*A**m*(A-H))
    xfactor=exp_interval(-k*bx*LN2LO)[1]
    return up(xfactor*total)


def finite_polynomial(poly,X,Y,a):
    L=1/(2*a);bx=X.bit_length()-1
    eps=F(2411,5000000)/(bx*LN2LO)
    price=exp_interval(2*a*L)[1]
    total=F(0)
    for ds,cs in poly.items():
        d,C=int(ds),F(cs)
        if not C:continue
        s=F(d,2)
        assert d>=3 and C>0
        first=exp_interval(-s*bx*LN2LO)[1]
        integ=positive_integral_upper(X,Y,L,s)
        boundary=2*eps*exp_interval((1-s)*bx*LN2LO)[1]/(L-bx*LN2HI)
        total+=C*price*(first+(F(1,2)+eps)*integ+boundary)
    return up(total)


def singleton_polynomial(poly,bits,a):
    total=F(0)
    for ds,cs in poly.items():
        d,C=int(ds),F(cs)
        if not C:continue
        t=F(d,2)-2*a
        assert d>=3 and C>0 and t>1
        total+=C*(exp_interval(-t*bits*LN2LO)[1]+exp_interval((1-t)*bits*LN2LO)[1]/(t-1))
    return up(total)


def main():
    ap=argparse.ArgumentParser();ap.add_argument('--source',type=Path,required=True);ap.add_argument('--bits',type=int,default=100);ap.add_argument('--output',type=Path,required=True);args=ap.parse_args()
    src=json.loads(args.source.read_text());a=F(src['a']);Ssum=Asum=F(0);rows=[]
    for row in src['upper']['pieces']:
        X,Y=int(row['X']),min(int(row['Y']),2**args.bits)
        if X>=Y:continue
        A=finite_polynomial(row['comparison']['repair'],X,Y,a)
        E=finite_polynomial(row['comparison']['deletion'],X,Y,a)
        Ssum+=A+E;Asum+=A;rows.append(dict(X=X,Y=Y,repair_upper=show(A),deletion_upper=show(E)))
    A=singleton_polynomial(src['upper']['tail_comparison']['repair'],args.bits,a)
    E=singleton_polynomial(src['upper']['tail_comparison']['deletion'],args.bits,a)
    Ssum=up(Ssum+A+E);Asum=up(Asum+A)
    out=dict(status='INDEPENDENT_POSITIVE_SERIES_UPPER_CHARGE_PASS',boundary_bits=args.bits,a=str(a),S_upper=show(Ssum),A_upper=show(Asum),S_exact=str(Ssum),A_exact=str(Asum),rows=rows,tail_S_upper=show(A+E),tail_A_upper=show(A),source_sha256=hashlib.sha256(args.source.read_bytes()).hexdigest(),script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),scope='New charging lemma only; changed singleton/cap/mixing interfaces and integrated closing remain separate obligations')
    args.output.write_text(json.dumps(out,indent=2)+'\n');print(out['status'],out['S_upper'],out['A_upper'])

if __name__=='__main__':main()
