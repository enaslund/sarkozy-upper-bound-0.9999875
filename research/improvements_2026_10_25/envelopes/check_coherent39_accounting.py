#!/usr/bin/env python3
"""Exact coefficient collection and finite product-price gates for39 traces."""
from collections import Counter,defaultdict
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations,product
from math import isqrt
from pathlib import Path
import argparse,json
from check_coherent_rectangle_covariance import dictionary,good,parts,two_matching

HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[2]


def sqrt_up(x):
    scale=2**140;n=isqrt(x.numerator*scale*scale//x.denominator)
    if F(n*n,scale*scale)<x:n+=1
    return F(n,scale)


def selected():
    raw,_=dictionary()
    out={s:c for s,c in raw.items() if all(good(s,s,k)for k in range(6))
         and sum(v%2==0 for v in s)>=3 and sum(v%2==1 for v in s)>=3}
    assert len(out)==39
    return out


def run():
    words=selected();reflect=lambda v:2*(5-v//2)+v%2
    half=lambda s:(frozenset(v for v in s if v<6),frozenset(reflect(v)for v in s if v>=6))
    assert Counter(map(len,words))==Counter({6:12,7:24,8:3})
    assert sum(abs(c)for c in words.values())==F(13,5)
    assert sum(c*c for c in words.values())==F(13,75)
    off=Counter();one=defaultdict(F);both=defaultdict(F)
    for s,t in product(words,repeat=2):
        a,b,c,d=parts(s,0);e,f,g,h=parts(t,0);options=[]
        if two_matching(a,e)and two_matching(c,g):
            options.append(('core',16*(2 if a==e else 1)*(2 if c==g else 1)))
        if two_matching(b,f)and two_matching(d,h):
            options.append(('private',(2 if b==f else 1)*(2 if d==h else 1)))
        assert options;off[min(options,key=lambda z:z[1])]+=1
        a,b=half(s);c,d=half(t);u,v=a^c,b^d;z=words[s]*words[t]
        if u and not v:one[tuple(sorted(u))]+=z
        if u and v:both[tuple(sorted(u)),tuple(sorted(v))]+=z
    one={s:c for s,c in one.items()if c};both={s:c for s,c in both.items()if c}
    assert off==Counter({('core',16):804,('core',32):56,('core',64):41,
                         ('private',1):184,('private',2):240,('private',4):196})
    assert all(len(s)==2 for s in one)and sum(abs(c)for c in one.values())==F(4,25)
    diagonal=defaultdict(F);unmatched=[]
    for(a,b),c in both.items():
        ac=set(a)&{0,1,4,5};ap=set(a)&{2,3};bc=set(b)&{0,1,4,5};bp=set(b)&{2,3}
        if ap and bp:diagonal['private']+=abs(c)
        elif ac and bc:diagonal['core']+=abs(c)*(1 if len(ac)==1 else 4)*(1 if len(bc)==1 else 4)
        else:unmatched.append((a,b,c));diagonal['cross']+=abs(c)
    assert diagonal=={'private':F(44,15),'core':F(3712,225),'cross':F(32,225)}
    assert len(unmatched)==16 and all(len(a)==len(b)==1 for a,b,c in unmatched)
    pure=sum(not(set(half(s)[0])&{2,3})for s in words);assert pure==13
    q=F(1,2**40);r=F(1,2**20);theta=(1-q)*(1-3*q)*(1-7*q)
    assert sqrt_up((5*r+30*q)**2+q*(4/(1-15*q)-1))/(1-q)<7*r
    assert sqrt_up((r*(1+5*r))**2+(6*r)**2)/(1-q)<7*r
    assert sqrt_up((5*q)**2+(4*r+q)**2)/(1-q)<7*r
    bd={1:F(0),2:q,3:2*r,4:2*r+q}
    density={2:2/(1-q),3:4/((1-q)*(1-3*q)),4:16/theta}
    supports=[set(s)for k in(2,3,4)for s in combinations(range(4),k)]
    residuals=[]
    for T in supports:
        subtotal=F(0)
        for S in supports:
            d=len(S^T);c=len(S&T);o=(2 if S==T else 1)*sqrt_up(density[len(S|T)])
            # A lower denominator keeps this check entirely outward.
            diag=(int(d!=0)+c*r+bd[len(S)]+bd[len(T)])/(1-2*q)
            if S==T:exception=(len(T)*q+bd[len(T)]**2)/(r*(1-q))
            else:exception=(bd[d]+c*q+bd[len(S)]*bd[len(T)])/(r*(1-q))
            subtotal+=sqrt_up(o*o+diag*diag+exception*exception)
        # sqrt15>3.87 is a rigorous lower denominator.
        residual=(subtotal+18)/F(387,100);assert residual<22
        residuals.append(residual)
    assert 2*sqrt_up(2)*sqrt_up(4/(1-15*q))<6
    assert 4/F(387,100)+11*6*r/F(387,100)<F(104,100)
    root30=sqrt_up(F(30));hz=F(259,1000);Rz=F(22);Rw=F(9)
    pure_prices=[2*F(9,2)+F(81,4)*r,
      2*(1+F(9,2)*r)*(root30*Rz+2*Rw),
      30*r*Rz*Rz+60*hz*Rz+30*hz*hz*r/(1-q)
        +4*root30*r*Rz*Rw+4*root30*hz*Rw+4*r*Rw*Rw,
      2*(1+F(9,2)*r)*282,
      2*282*(root30*(hz+r*Rz)+2*r*Rw),282**2*r,F(61)]
    caps=list(map(F,('9.1','278','400','565','801','1','61')))
    assert all(x<=y for x,y in zip(pure_prices,caps))and sum(caps)<2300
    assert 4*root30*F(1001,1000)*6<132
    assert 30*(2*hz*24+24**2*r+hz*hz*q*r/(1-q))<375
    assert 4*(2*F(501,1000)*6+36*r+F(501,1000)**2*q*r/(1-q))<26
    assert 2*(root30+2)*F(104,100)*F(1001,1000)*282<4500
    mixed_caps=list(map(F,(91,61,132,375,26,566,4500,1)))
    assert sum(mixed_caps)<6000
    assert F(13,15)*2300+F(26,15)*6000<12500
    assert 12*6+3*24==144
    return dict(status='PASS_EXACT_COHERENT39_ACCOUNTING',
      scope='Exact dictionary collection and scalar product-price gates; the operator factorizations are proved in the companion note.',
      off_diagonal_counts={str(k):v for k,v in off.items()},one_sided=[dict(support=s,coefficient=str(c))for s,c in one.items()],
      diagonal_weights={k:str(v)for k,v in diagonal.items()},
      degree_counts={'6':12,'7':24,'8':3},pure_core_terms=13,mixed_terms=26,
      maximum_product_residual=str(max(residuals)),pure_core_unit_prices=list(map(str,pure_prices)),
      mixed_unit_caps=list(map(str,mixed_caps)),linear_total_cap='12500',exceptional_matchings=144)


def main():
    ap=argparse.ArgumentParser();ap.add_argument('--output',type=Path,required=True);args=ap.parse_args()
    result=run();paths=[Path(__file__),HERE/'FINITE_COHERENT39_CHAMBER.md',HERE/'check_coherent_rectangle_covariance.py']
    result['source_sha256']={str(p.relative_to(ROOT)):sha256(p.read_bytes()).hexdigest()for p in paths}
    args.output.write_text(json.dumps(result,indent=2)+'\n');print(result['status'])


if __name__=='__main__':main()
