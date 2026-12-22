"""Standalone rational interval arithmetic, adapted from the Astra handoff.

No C7 resource or closing constants are imported.
"""
from __future__ import annotations
from fractions import Fraction as F
from math import factorial, comb, isqrt
from functools import lru_cache
from decimal import Decimal, localcontext
from pathlib import Path
import argparse, json, hashlib

SCALE = 10**48

def fl(x:F)->F: return F(x.numerator*SCALE//x.denominator,SCALE)
def ce(x:F)->F: return -fl(-x)
class I:
    __slots__=('lo','hi')
    def __init__(self, lo=0, hi=None):
        self.lo=F(str(lo)) if not isinstance(lo,F) else lo
        self.hi=self.lo if hi is None else (F(str(hi)) if not isinstance(hi,F) else hi)
        assert self.lo<=self.hi
    @staticmethod
    def cv(x): return x if isinstance(x,I) else I(x)
    def __add__(self,x):
        x=self.cv(x); return I(fl(self.lo+x.lo),ce(self.hi+x.hi))
    __radd__=__add__
    def __neg__(self): return I(-self.hi,-self.lo)
    def __sub__(self,x): return self+-self.cv(x)
    def __rsub__(self,x): return self.cv(x)+-self
    def __mul__(self,x):
        x=self.cv(x); a=[self.lo*x.lo,self.lo*x.hi,self.hi*x.lo,self.hi*x.hi]
        return I(fl(min(a)),ce(max(a)))
    __rmul__=__mul__
    def __truediv__(self,x):
        x=self.cv(x); assert not (x.lo<=0<=x.hi)
        return self*I(fl(1/x.hi),ce(1/x.lo))
    def __rtruediv__(self,x): return self.cv(x)/self
    def __pow__(self,n):
        assert isinstance(n,int) and n>=0
        if n==0:return I(1)
        out=I(1); v=self
        while n:
            if n&1:out=out*v
            v=v*v;n//=2
        return out
    def sqrt(self):
        assert self.lo>=0
        def low(x): return F(isqrt(x.numerator*SCALE*SCALE//x.denominator),SCALE)
        l=low(self.lo);h=low(self.hi)
        if h*h<self.hi:h+=F(1,SCALE)
        return I(l,h)
    def exp(self): return I(exp_point(self.lo).lo,exp_point(self.hi).hi)
    def cosh(self):return (self.exp()+(-self).exp())/2
    def sinh(self):return (self.exp()-(-self).exp())/2

@lru_cache(maxsize=4096)
def exp_point(x:F)->I:
    if x<0: return 1/exp_point(-x)
    assert x<10
    t=F(1); total=F(1)
    N=100
    for k in range(1,N+1):t*=x/k;total+=t
    first=t*x/(N+1)
    tail=first/(1-x/(N+2))
    return I(fl(total),ce(total+tail))

def fmt(x:F)->str:
    with localcontext() as c:
        c.prec=65
        return str(Decimal(x.numerator)/Decimal(x.denominator))
def enc(x):
    if isinstance(x,I): return {'lower':str(x.lo),'upper':str(x.hi), 'lower_decimal':fmt(x.lo),'upper_decimal':fmt(x.hi)}
    if isinstance(x,F):return str(x)
    if isinstance(x,dict):return {k:enc(v) for k,v in x.items()}
    if isinstance(x,(tuple,list)):return [enc(v) for v in x]
    return x

