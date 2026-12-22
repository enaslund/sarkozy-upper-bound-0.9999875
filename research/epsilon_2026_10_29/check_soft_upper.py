"""Rational matrix test for the 14 dense comparisons."""
from fractions import Fraction as F
from pathlib import Path
from itertools import combinations
from math import prod

ROOT = Path(__file__).resolve().parents[2]


def stars(mat):
    n=len(mat);out={}
    for side in (0,1):
        for i in range(n):
            vals=mat[i]if side==0 else [mat[j][i]for j in range(n)]
            for k in range(2,n+1):
                for S in combinations([j for j,v in enumerate(vals)if v],k):
                    out[side,i,S]=(-1 if side==0 and k%2 else 1)*prod(vals[j]for j in S)
    return out


def matrix_gate(old,new,ks,ka,laws=None):
    n=len(old);so=stars(old)
    if laws is None:sn=stars(new)
    else:
        assert sum(w for w,g in laws)==1 and min(w for w,g in laws)>0
        sn={}
        for weight,mat in laws:
            for key,v in stars(mat).items():sn[key]=sn.get(key,F(0))+weight*v
        new=[[sum(w*g[i][j]for w,g in laws)for j in range(n)]for i in range(n)]
    supp=sorted({S for side,i,S in so.keys()|sn.keys()});idx={s:i for i,s in enumerate(supp)}
    B=[[F(0)for _ in supp]for _ in range(n)];C=[row[:]for row in B]
    for key in so.keys()|sn.keys():
        side,i,S=key;(B if side==0 else C)[i][idx[S]]=sn.get(key,0)-so.get(key,0)
    A=[[new[i][j]-old[i][j]for j in range(n)]for i in range(n)]
    def psd(a):
        a=[row[:]for row in a]
        for i in range(len(a)):
            assert a[i][i]>0,('nonpositive rational pivot',i)
            for j in range(i+1,len(a)):
                for k in range(j,len(a)):
                    a[j][k]-=a[j][i]*a[i][k]/a[i][i];a[k][j]=a[j][k]
        return True
    for kind,cap in [('S',ks),('A',ka)]:
        H=[[(A[i][j]-A[j][i])/2 if kind=='S'else(A[i][j]+A[j][i])/2
            for j in range(n)]for i in range(n)]
        T=[[(B[i][j]+C[i][j])/2 if kind=='S'else(C[i][j]-B[i][j])/2
            for j in range(len(supp))]for i in range(n)]
        gram=[[sum((T[i][u]*T[j][u]for u in range(len(supp))),F(0))/cap
               for j in range(n)]for i in range(n)]
        for sign in (-1,1):
            R=[[(cap if i==j else F(0))-gram[i][j]+(sign*H[i][j]if kind=='A'else 0)
                for j in range(n)]for i in range(n)]
            J=[[sign*H[i][j]if kind=='S'else F(0)for j in range(n)]for i in range(n)]
            block=[[R[i%n][j%n]if i//n==j//n else(-J[i%n][j%n]if i<n else J[i%n][j%n])
                    for j in range(2*n)]for i in range(2*n)]
            psd(block)
    return supp
