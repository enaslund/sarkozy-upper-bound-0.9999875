#!/usr/bin/env python3
from fractions import Fraction as F
from pathlib import Path
from math import isqrt
from collections import defaultdict
from hashlib import sha256
import json,csv,ast
HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[2]
CLAIM=ROOT/'research/four_routes_2026_10_26/folded_states/middle_density_histogram.json'
PART=ROOT/'research/advance_2026_10_24/global/final_budget_partitions'
SOURCE=ROOT/'research/push_2026_10_25/global/refined_L570_source.json'
HELPER=HERE/'check_middle_cardinality_independently.py'
# Reuse only our separately coded interval functions, not its top-level run.
tree=ast.parse(HELPER.read_text());fn=ast.Module(body=[x for x in tree.body if isinstance(x,ast.FunctionDef) and x.name in ['logarithm','exponential']],type_ignores=[])
exec(compile(fn,str(HELPER),'exec'))
claim=json.loads(CLAIM.read_text());source=json.loads(SOURCE.read_text());pieces=source['middle']['pieces'];inputs=json.loads((PART/'exact_block_inputs.json').read_text())
for name,digest in claim['source_sha256'].items():assert sha256((ROOT/name).read_bytes()).hexdigest()==digest
for name,digest in inputs['source_sha256'].items():assert sha256((ROOT/name).read_bytes()).hexdigest()==digest
readcsv=lambda p:list(csv.DictReader(p.open()))
bins=readcsv(PART/'exact_block_bins.csv');parts=readcsv(PART/'exact_block_parts.csv');hist=readcsv(PART/'exact_block_histogram.csv')
assert int(inputs['budgets'][1]['budget_integer_2pow40'])==570*2**40
assert sha256((PART/'exact_block_histogram.csv').read_bytes()).hexdigest()==source['exact_log_budget_middle']['histogram_sha256']
groups={};selected_rows=blocks=0
for row in hist:
 if int(row['budget_id'])!=1:continue
 part=parts[int(row['part_id'])];lo,hi=int(part['lo']),int(part['hi'])
 relevant=[p for p in pieces[:6] if int(p['X'])<=lo and hi<=int(p['Y'])]
 if not relevant:continue
 assert len(relevant)==1
 p=relevant[0];j=int(row['first_bin']);bucket=int(row['price_bucket']);count=int(row['blocks'])
 assert count>0 and 1<=bucket<=65536
 assert int(bins[j]['lo'])<hi and int(bins[j]['hi'])>lo
 key=(int(p['X']),j)
 if key not in groups:groups[key]=[0,0,set()]
 z=groups[key];z[0]=max(z[0],bucket);z[1]+=count;z[2].add(int(row['part_id']))
 selected_rows+=1;blocks+=count
assert len(groups)==526 and selected_rows==979 and blocks==12115
th=F(1014587,10**6);kap=F(98861,100000)
assert 11<=12*kap/th<12/th
bysource={int(p['X']):p for p in pieces};gates=[]
for c in claim['rows']:
 p=bysource[int(c['piece_X'])];x,y=int(p['X']),int(p['Y']);b=int(c['least_prime_lower']);cap=F(c['block_log_upper'])
 if c['mode']=='authenticated_joint_histogram':
  j=int(c['first_bin']);bucket,count,partids=groups.pop((x,j))
  assert bucket==c['price_bucket'] and count==c['blocks'] and sorted(partids)==c['parts']
  assert b==max(x,int(bins[j]['lo'])) and cap==F(570*bucket,65536)
 else:
  lx=logarithm(x);ly=logarithm(y);n=int(c['cardinality_upper'])
  assert F(c['log_X_lower'])<=lx[0] and ly[1]<=F(c['log_Y_upper'])
  assert (n+1)*lx[0]>570 and n*lx[1]<=570
  assert b==x and cap==min(F(570),n*F(c['log_Y_upper']))
 w={k:F(v) for k,v in p['local']['weights'].items()};r=F(10**60,isqrt(b*10**120));q=r*r;qx=F(1,x);rx=F(1,isqrt(x))
 assert b*r*r>=1
 f,h=(F(p['local']['rows']['1'][k]['hi'])for k in ['f','h'])
 gscoef=20/((1-2*qx)*(1-3*qx))+4/(1-2*qx)+2/(1-qx)
 gacoef=4*(1+8*rx)/((1-2*qx)*(1-3*qx))+2/(1-qx)
 goodS=(6*w['vR']+2*w['vD']*(f+h))*r**3+w['R']*gscoef*r**4
 badS=2*w['vC']*r**4+2*w['C']*r**5/(1-q)**2
 goodA=w['R']*gacoef*r**3;badA=2*w['C']*r**4/(1-q)
 ts,ta=badS/(goodS+badS),badA/(goodA+badA)
 assert ts==F(c['symmetric_bad_fraction_upper']) and ta==F(c['skew_bad_fraction_upper'])
 _,top=exponential(cap*(th-1));bottom,_=exponential(cap*(1-kap));assert bottom>1/kap
 C=(top-1)/(kap-1/bottom);assert C<=F(c['scalar_C_upper'])
 assert ts*(1+C)<=F(c['symmetric_gate_upper'])<1
 assert ta*(1+C)<=F(c['skew_gate_upper'])<1
 gates.append(max(F(c['symmetric_gate_upper']),F(c['skew_gate_upper'])))
assert not groups and len(gates)==553
margin=F(1,825)-F(9,10000)-F(1,1000)*(th-1)/(2-th)
assert margin==F(claim['analytic_error_margin'])>0
files=[Path(__file__),HELPER,CLAIM,SOURCE,PART/'exact_block_inputs.json',PART/'exact_block_histogram.csv',ROOT/'research/roadmap_2026_10_18/item06/exact_block_starts.cpp']
out=dict(status='PASS_INDEPENDENT_JOINT_HISTOGRAM_DENSITY_1014587_1000000',theta=str(th),kappa=str(kap),good_exponent=str(12*kap/th),histogram_rows=selected_rows,actual_blocks=blocks,histogram_groups=526,cardinality_pieces=27,total_gates=len(gates),worst_gate=str(max(gates)),error_margin=str(margin),source_sha256={str(p.relative_to(ROOT)):sha256(p.read_bytes()).hexdigest()for p in files},scope='Independent regrouping of all authenticated histogram rows and rational log/exp gates. Existing sieve count certificate is a shared premise; no prime partition or scalar price change.')
record = json.loads((HERE/'independent_middle_histogram_review.json').read_text())
assert out == record, "Reconstructed middle gates differ from the record"
print(out['status'],len(gates),float(max(gates)),margin)
