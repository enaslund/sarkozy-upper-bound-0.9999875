#!/usr/bin/env python3
"""Independent exact sieve and rational interval Taylor moment replay."""
from pathlib import Path
from fractions import Fraction as F
from math import isqrt
import csv,json,hashlib,time,argparse
from check_exact_block_price_review import I
from check_upper_block_charge_review import up,show
ROOT=Path(__file__).resolve().parents[3]
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def sqr(z):return z*z
def sqrt(z):
 assert z.lo>=0
 s=10**80
 a=isqrt(z.lo.numerator*s*s//z.lo.denominator)
 b=isqrt(z.hi.numerator*s*s//z.hi.denominator)
 if F(b*b,s*s)<z.hi:b+=1
 return I(F(a,s),F(b,s))
def triple(x,theta):
 d=sqrt(x+1)/(x-1);y=(theta*x.log()).exp()
 b=1/(2*(x+1))-1/(x-1)
 bp=1/sqr(x-1)-1/(2*sqr(x+1))
 dy=theta*y/x;ddy=theta*(theta-1)*y/sqr(x)
 dd=d*b;ddd=d*(sqr(b)+bp)
 v=d*(y-1);v1=dd*(y-1)+d*dy
 v2=ddd*(y-1)+2*dd*dy+d*ddy
 return (1+v).log(),v1/(1+v),v2/(1+v)-sqr(v1/(1+v))
def enc(x):return {'lo':str(x.lo),'hi':str(x.hi),'upper_decimal':show(x.hi)}
def main():
 ap=argparse.ArgumentParser();ap.add_argument('--moment',type=Path,required=True);ap.add_argument('--output',type=Path,required=True);a=ap.parse_args();started=time.monotonic()
 m=json.loads(a.moment.read_text());p=ROOT/Path(m['statistics']);assert sha(p)==m['statistics_sha256'];rows=list(csv.DictReader(p.open()));Q=m['Q3'];c=F(m['c']);K=m['K'];theta=4*c
 assert 0<c<=F(1,16) and m['fixed_square_step']==144 and m['ordinary_inclusion']=='sqrt(p+1)/(p-1)'
 # Odd-only sieve, entirely independent of worker's statistics producer.
 sieve=bytearray(b'\1')*((Q+1)//2);sieve[0]=0
 for v in range(3,isqrt(Q-1)+1,2):
  if sieve[v//2]:
   start=v*v//2;n=(len(sieve)-1-start)//v+1;sieve[start::v]=b'\0'*n
 assert int(rows[0]['lo'])==2**16 and int(rows[-1]['hi'])==Q
 last=2**16;total=0;tail=I(0);checks=[]
 for j,raw in enumerate(rows):
  L,U,n,S1,S2=[int(raw[k])for k in ('lo','hi','count','sum_p','sum_p2')];assert L==last and L<U;last=U
  primes=[p for p in range(L+(3-L)%4,U,4)if sieve[p//2]]
  assert (len(primes),sum(primes),sum(p*p for p in primes))==(n,S1,S2),(j,L,U)
  total+=n;mid=F(L+U,2);c1=S1-n*mid;c2=S2-2*mid*S1+n*mid*mid;assert c2>=0
  h,hp,_=triple(I(mid),theta);_,_,hpp=triple(I(L,U),theta)
  term=n*h+c1*hp+F(1,2)*c2*hpp;tail+=term
  checks.append({'lo':L,'hi':U,'count':n,'centered_square_sum':str(c2),'independent_upper':show(term.hi)})
  if j%500==0:print('checked bins',j,'of',len(rows),flush=True)
 small=I(0);smalln=0
 for p in range(7,2**16,4):
  if sieve[p//2]:
   d=sqrt(I(p+1))/(p-1);small+=(1+d*((theta*I(p).log()).exp()-1)).log();smalln+=1
 fixed=2*c*I(144*K).log();lm=fixed+small+tail;M=lm.exp()
 # The author 80-digit enclosure is not imposed as an exact rounding convention.
 # Compare both independently valid enclosures after a conservative 30-digit outward rounding.
 scale=10**30;claimed=F(m['R']['hi']);cap=F(-((-claimed.numerator*scale)//claimed.denominator),scale)
 assert M.hi<=cap,(show(M.hi),str(cap))
 out={'status':'PASS_INDEPENDENT_EXACT_SIEVE_AND_TAYLOR_MOMENT','c':str(c),'K':K,'Q':Q,'statistics_sha256':sha(p if isinstance(p,Path) else ROOT/Path(m['statistics'])),'moment_sha256':sha(a.moment),'script_sha256':sha(Path(__file__)),'finite_bins':len(rows),'finite_tail_primes':total,'small_primes':smalln,'fixed_log':enc(fixed),'small_log':enc(small),'tail_log':enc(tail),'log_moment':enc(lm),'moment':enc(M),'operative_upper_30digits':str(cap),'rows':checks,'seconds':time.monotonic()-started,'scope':'Independent arithmetic and exact finite prime statistics. New Bernoulli/square-step proof and full source closing are separate obligations.'}
 a.output.write_text(json.dumps(out,indent=2)+'\n');print(out['status'],show(M.hi),out['seconds'])
if __name__=='__main__':main()
