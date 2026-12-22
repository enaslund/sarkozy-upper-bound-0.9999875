#!/usr/bin/env python3
"""Fresh18-label LC/CL scalar replay from explicit graph orders.

The original observed cap and full marginal variance are retained from
P27.13; every new count, matrix, repair, transport and block gate is
rebuilt here without the historical local certificate.
"""
from fractions import Fraction as F
from itertools import combinations
from review_interval import I, fmt

def count(prof,z,r,q):
    lo=I(1);hi=I(1)
    for t,n in enumerate(prof):
        if not n: continue
        a=(t-3)*2**(t-1)+2 if t else 0
        b=2**(t-1)-1 if t else 0
        lower=1-a*r-(b+2**t*z)*q
        upper=1+a*r+b*q
        assert lower.lo>0
        lo*=lower**n;hi*=upper**n
    return lo,hi

def prove():
    cperm=[2,5,4,1,0,3]
    perm=[[int(j==cperm[i]) for j in range(6)] for i in range(6)]
    eye=[[int(i==j) for j in range(6)] for i in range(6)]
    trans=lambda a:[list(x) for x in zip(*a)]
    mul=lambda a,b:[[sum(a[i][k]*b[k][j] for k in range(6))
                     for j in range(6)] for i in range(6)]
    p2=mul(perm,perm)
    assert mul(p2,perm)==eye and mul(perm,trans(perm))==eye
    minus=[[perm[i][j]-perm[j][i] for j in range(6)] for i in range(6)]
    plus=[[perm[i][j]+perm[j][i] for j in range(6)] for i in range(6)]
    m2=mul(minus,minus);pl2=mul(plus,plus)
    assert all(-m2[i][j]==2*eye[i][j]-perm[i][j]-p2[i][j]
               for i in range(6) for j in range(6))
    assert all(pl2[i][j]==2*eye[i][j]+perm[i][j]+p2[i][j]
               for i in range(6) for j in range(6))
    subsets=[x for n in range(2,7) for x in combinations(range(6),n)]
    assert len(subsets)==57
    assert all(len({cperm[i] for i in subset})==len(subset) for subset in subsets)
    vertices=[(a,b) for a in range(3) for b in range(3)]
    adj=[{j for j,(c,d) in enumerate(vertices) if a!=c and b!=d}
         for a,b in vertices]
    orders=[(0,4,2,6,5,1,7,3,8),(0,3,7,2,4,6,5,1,8)]
    profiles=[]
    for order,pins in zip(orders,[set(),{0,3,6}]):
        seen=set();h=[0]*9
        for i in order:
            t=len(adj[i]&seen)+(i in pins)
            h[t]+=1;seen.add(i)
        assert seen==set(range(9))
        profiles.append([2*x for x in h])
    assert profiles[0]==[2,4,6,4,2,0,0,0,0]
    assert profiles[1]==[0,4,6,6,2,0,0,0,0]
    oldprofile=[0]*4+profiles[0][:5]
    assert oldprofile==[0,0,0,0,2,4,6,4,2]
    q=I(F(1,167*2**40));r=q.sqrt()
    l0,u0=count(oldprofile,36,r,q)
    lh,uh=count(profiles[0],18,r,q)
    lc,uc=count(profiles[1],36,r,q)
    r0=u0/l0
    gc=F('.079761731');btop=F('39236.89926')
    c1=r*(1+q).sqrt()/(1-q)
    f_lc=r0-1;s_lc=(1+c1)*c1/2
    corr_lc=2*f_lc*c1
    ds_lc=r0*(s_lc+gc*r+corr_lc)/r
    da_lc=r0*(s_lc+corr_lc)/r
    ds=16/(1-10*r-295*q)
    rem=(57*ds**2+192)*q;zz=1-rem
    assert zz.lo>0
    e=rem/zz;gamma=1+5*c1
    c=(gamma*r+rem)/zz
    s=(gamma*I(3).sqrt()*r/2+rem)/zz
    rawlower=lc/uh;rawupper=uc/lh+18**2*2**6*q
    r1=I(max(((1+rem)/rawlower).hi,(rawupper/zz).hi))
    rho=r1*(c+e**2)
    kinf=8*r1/zz.sqrt()
    target=r1.sqrt()*(I(btop).sqrt()*r+e)
    sup=r0*r1-1
    f_cl=sup+kinf*target/(1-rho)
    corr_cl=2*f_cl*(c+e)
    ds_cl=r0*(s+gc*r+corr_cl)/r
    da_cl=r0*(c+corr_cl)/r
    old_obs=r0*(gc*r+btop*q)
    old_full=r0*(F('5.65086987')*r+btop*q)
    new_lc=r0*(c1+corr_lc+btop*q)
    new_cl=r0*(c+corr_cl+btop*q)
    gate_lc=(old_obs**2+new_lc**2)/r
    gate_cl=(old_obs**2+new_cl**2)/r
    for bound,cap in [(ds_lc,F('.5810')),(da_lc,F('.5012')),
                      (ds_cl,F('.9486')),(da_cl,F('1.0028'))]:
        assert bound.hi<cap
    assert rho.hi<1 and sup.hi<1
    assert (2*f_lc).hi<1 and (2*f_cl).hi<1
    assert max(old_full.hi,new_lc.hi,new_cl.hi)<F(1,2)
    assert gate_lc.hi<F('.5012') and gate_cl.hi<F('.9486')
    return locals()

if __name__=='__main__':
    result=prove()
    for key in ['r0','r1','ds_lc','da_lc','ds_cl','da_cl','f_cl','gate_lc','gate_cl']:
        print(key,fmt(result[key].hi))
    print('PASS_FRESH_LC_CL_COUNTS_REPAIRS_AND_BLOCK_GATES')
