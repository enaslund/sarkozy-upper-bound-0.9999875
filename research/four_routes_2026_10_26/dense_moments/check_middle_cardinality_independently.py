#!/usr/bin/env python3
from fractions import Fraction as F
from pathlib import Path
from math import isqrt
from hashlib import sha256
import json
HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[2]
SOURCE=ROOT/'research/push_2026_10_25/global/refined_L570_source.json'
CLAIM=ROOT/'research/four_routes_2026_10_26/folded_states/middle_density_cardinality.json'
UPPER=ROOT/'research/four_routes_2026_10_26/folded_states/upper_neumann_refined.json'
def logarithm(n):
 k=n.bit_length()-1;x=F(n,2**k)
 def series(t):
  total=F(0);p=t
  for j in range(90):total+=2*p/(2*j+1);p*=t*t
  return total,total+2*p/(181*(1-t*t))
 a,b=series(F(1,3));c,d=series((x-1)/(x+1));return k*a+c,k*b+d
def exponential(x):
 assert x>=0
 n=(2*x.numerator)//x.denominator+100
 term=F(1);total=term
 for j in range(1,n+1):term*=x/j;total+=term
 nxt=term*x/(n+1);return total,total+nxt/(1-x/F(n+2))
claim=json.loads(CLAIM.read_text());source=json.loads(SOURCE.read_text());theta=F(634,625);kap=11*theta/12
rows=[]
for p,c in zip(source['middle']['pieces'],claim['pieces']):
 x,y=int(p['X']),int(p['Y']);lx=logarithm(x);ly=logarithm(y)
 assert F(c['log_X_lower'])<=lx[0] and ly[1]<=F(c['log_Y_upper'])
 n=int(c['cardinality_upper']);cap=F(c['block_log_upper'])
 assert (n+1)*lx[0]>570 and n*lx[1]<=570
 assert cap==min(F(570),n*F(c['log_Y_upper']))
 w={k:F(v) for k,v in p['local']['weights'].items()};scale=10**60;r=F(scale,isqrt(x*scale*scale));q=r*r
 assert x*r*r>=1
 f,h=(F(p['local']['rows']['1'][k]['hi'])for k in ['f','h']);z=F(1,x);rx=F(1,isqrt(x))
 gscoef=20/((1-2*z)*(1-3*z))+4/(1-2*z)+2/(1-z)
 gacoef=4*(1+8*rx)/((1-2*z)*(1-3*z))+2/(1-z)
 goodS=(6*w['vR']+2*w['vD']*(f+h))*r**3+w['R']*gscoef*r**4
 badS=2*w['vC']*r**4+2*w['C']*r**5/(1-q)**2
 goodA=w['R']*gacoef*r**3;badA=2*w['C']*r**4/(1-q)
 ts,ta=badS/(goodS+badS),badA/(goodA+badA)
 assert ts==F(c['symmetric_bad_fraction_upper']) and ta==F(c['skew_bad_fraction_upper'])
 _,top=exponential(cap*(theta-1));bottom,_=exponential(cap*(1-kap))
 C=(top-1)/(kap-1/bottom);assert C<=F(c['scalar_C_upper'])
 assert ts*(1+C)<=F(c['symmetric_gate_upper'])<1
 assert ta*(1+C)<=F(c['skew_gate_upper'])<1
 rows.append(dict(X=x,count=n,cap=str(cap),max_gate=str(max(F(c['symmetric_gate_upper']),F(c['skew_gate_upper'])))))
uppermax=F(0);upperx=None
for row in json.loads(UPPER.read_text())['rows']:
 r=F(1,isqrt(int(row['X'])));w=F(row['weights']['CC']);v=F(row['reserved_weights']['CC'])
 s3=F(row['comparison']['repair']['3'])+F(row['comparison']['deletion']['3'])
 ratio=4*(w+v*r)*r**3/s3
 if ratio>uppermax:uppermax,upperx=ratio,row['X']
assert uppermax<F(1,10**16)
margin=F(1,825)-F(9,10000)-F(1,1000)*(theta-1)/(2-theta)
assert margin==F(2749,9240000)==F(claim['analytic_error_margin'])
files=[Path(__file__),SOURCE,CLAIM,UPPER]
out=dict(status='PASS_INDEPENDENT_CARDINALITY_DENSITY_634_625_AND_REFINED_UPPER_PACKET',theta=str(theta),pieces=rows,refined_upper_bad_fraction=str(uppermax),refined_upper_worst_X=upperx,refined_upper_bad_fraction_display=float(uppermax),error_margin=str(margin),source_sha256={str(p.relative_to(ROOT)):sha256(p.read_bytes()).hexdigest()for p in files},scope='Actual unchanged pieces/weights/partitions; source scalar charges separate. Every middle packet gate checked with independent rational log/exp series; new upper source bad fraction rechecked.')
(HERE/'independent_middle_cardinality_review.json').write_text(json.dumps(out,indent=2)+'\n')
print(out['status'],len(rows),float(uppermax),margin)
