#!/usr/bin/env python3
"""Joint least-prime/product-bucket moment gates, unchanged partition.

Uses the already authenticated actual block histogram only for the first
six pieces. Beyond them the elementary piece cardinality gate suffices.
No sieve, law, partition, weight or scalar charge is changed.
"""
from pathlib import Path
from fractions import Fraction as F
from math import isqrt,ceil
from collections import defaultdict
import sys,csv,json,hashlib
HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[2]
COORD=HERE.parent/'coordinator_review'
sys.path.insert(0,str(COORD))
from check_completed_block_moments import exp_bounds
from check_middle_density_cardinality import logbounds
SOURCE=ROOT/'research/push_2026_10_25/global/refined_L570_source.json'
PART=ROOT/'research/advance_2026_10_24/global/final_budget_partitions'
THETA=F(1014587,10**6);KAPPA=F(98861,100000)
FILES={SOURCE,Path(__file__),HERE/'check_middle_density_cardinality.py',COORD/'check_completed_block_moments.py'}
def read(p):FILES.add(p);return json.loads(p.read_text())
def csvread(p):FILES.add(p);return list(csv.DictReader(p.open()))
def up(x):return F(ceil(x*10**15),10**15)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()

def fraction_bounds(piece,b):
    x=int(piece['X']);l=piece['local'];w={k:F(v)for k,v in l['weights'].items()}
    r=F(10**60,isqrt(b*10**120));q=r*r
    f=F(l['rows']['1']['f']['hi']);h=F(l['rows']['1']['h']['hi'])
    qx=F(1,x);rx=F(1,isqrt(x))
    gS=20/((1-2*qx)*(1-3*qx))+4/(1-2*qx)+2/(1-qx)
    gA=4*(1+8*rx)/((1-2*qx)*(1-3*qx))+2/(1-qx)
    gs=6*w['vR']+2*w['vD']*(f+h)+w['R']*gS*r;ga=w['R']*gA
    bs=2*w['vC']*r+2*w['C']*r*r/(1-q)**2;ba=2*w['C']*r/(1-q)
    return bs/(gs+bs),ba/(ga+ba)

def gate(piece,b,L):
    ts,ta=fraction_bounds(piece,b)
    _,top=exp_bounds(L*(THETA-1),100)
    bottom,_=exp_bounds(L*(1-KAPPA),100)
    assert bottom>1/KAPPA
    C=up((top-1)/(KAPPA-1/bottom))
    gs,ga=up(ts*(1+C)),up(ta*(1+C))
    assert max(gs,ga)<1
    return dict(piece_X=piece['X'],least_prime_lower=b,block_log_upper=str(L),
        scalar_C_upper=str(C),symmetric_bad_fraction_upper=str(ts),skew_bad_fraction_upper=str(ta),
        symmetric_gate_upper=str(gs),skew_gate_upper=str(ga))

def main():
    data=read(SOURCE);pieces=data['middle']['pieces'];binding=data['exact_log_budget_middle']
    inputs=read(PART/'exact_block_inputs.json');run=read(PART/'exact_block_run.json')
    charges=read(ROOT/'research/push_2026_10_25/global/refined_L570_charges.json')
    for filename in ['exact_block_inputs.json','exact_block_run.json','exact_block_histogram.csv']:
        p=PART/filename;FILES.add(p)
        assert sha(p)==charges['source_sha256_manifest'][str(p.relative_to(ROOT))]
    assert run['status']=='PASS_EXACT_PRIME_BLOCK_STARTS'
    assert inputs['log_bits']==40 and inputs['price_bits']==16
    assert sha(PART/'exact_block_histogram.csv')==binding['histogram_sha256']
    for filename in ['exact_block_bins.csv','exact_block_parts.csv','exact_block_budgets.txt']:
        p=PART/filename;FILES.add(p)
        assert sha(p)==inputs['source_sha256'][str(p.relative_to(ROOT))]
    bins=csvread(PART/'exact_block_bins.csv');parts=csvread(PART/'exact_block_parts.csv')
    assert [(int(p['lo']),int(p['hi']))for p in parts]==list(zip(inputs['mandatory_cuts'],inputs['mandatory_cuts'][1:]))
    assert F(inputs['budgets'][1]['budget'])==570
    budget=int(inputs['budgets'][1]['budget_integer_2pow40']);assert budget==570*2**40
    groups={};blocks=0;source_rows=0;part_counts=defaultdict(int)
    for row in csvread(PART/'exact_block_histogram.csv'):
        if int(row['budget_id'])!=1:continue
        part_id=int(row['part_id']);part=parts[part_id];low,high=int(part['lo']),int(part['hi'])
        if not(int(pieces[0]['X'])<=low<2**25):continue
        i=next(i for i,p in enumerate(pieces)if int(p['X'])<=low and high<=int(p['Y']))
        assert i<6
        j=int(row['first_bin']);k=int(row['price_bucket']);count=int(row['blocks'])
        assert count>0 and 1<=k<=2**16
        assert int(bins[j]['lo'])<high and int(bins[j]['hi'])>low
        key=i,j
        if key not in groups:groups[key]=dict(bucket=k,blocks=0,parts=set())
        groups[key]['bucket']=max(groups[key]['bucket'],k);groups[key]['blocks']+=count;groups[key]['parts'].add(part_id)
        blocks+=count;source_rows+=1;part_counts[part_id]+=count
    # Coverage follows from using every selected-budget histogram row in
    # these six mandatory pieces; each authenticated actual block has a row.
    assert len(groups)==526 and len(part_counts)==6
    rows=[]
    for (i,j),z in sorted(groups.items()):
        b=max(int(pieces[i]['X']),int(bins[j]['lo']))
        L=F(budget*z['bucket'],2**56)
        r=gate(pieces[i],b,L)
        r.update(mode='authenticated_joint_histogram',first_bin=j,price_bucket=z['bucket'],blocks=z['blocks'],parts=sorted(z['parts']))
        rows.append(r)
    for piece in pieces[6:]:
        x,y=int(piece['X']),int(piece['Y']);lx,_=logbounds(x);_,ly=logbounds(y)
        n=570//lx;assert (n+1)*lx>570
        r=gate(piece,x,min(F(570),n*ly));r.update(mode='piece_cardinality',cardinality_upper=int(n),log_X_lower=str(lx),log_Y_upper=str(ly))
        rows.append(r)
    assert 11<=12*KAPPA/THETA<12/THETA
    worst=max(rows,key=lambda r:max(F(r['symmetric_gate_upper']),F(r['skew_gate_upper'])))
    margin=F(1,825)-F(9,10000)-F(1,1000)*(THETA-1)/(2-THETA)
    assert margin>0
    out=dict(status='PASS_EXACT_MIDDLE_DENSITY_1014587_1000000',theta=str(THETA),
        kappa=str(KAPPA),good_field_exponent=str(12*KAPPA/THETA),proved_good_field_exponent=11,
        field_exponent=str(12/THETA),physical_exponent=str(72/THETA),
        histogram_groups=len(groups),histogram_rows=source_rows,actual_blocks=blocks,
        remaining_pieces=27,worst=worst,analytic_error_margin=str(margin),rows=rows,
        scope='Same authenticated570 partition and physical laws. Joint least-prime/product-bucket check only strengthens selected-packet moment gates; no scalar charge changes.',
        source_sha256={str(p.relative_to(ROOT)):sha(p)for p in sorted(FILES)})
    (HERE/'middle_density_histogram.json').write_text(json.dumps(out,indent=2)+'\n')
    print(out['status'],out['theta'],len(rows),float(max(F(worst['symmetric_gate_upper']),F(worst['skew_gate_upper']))),worst['least_prime_lower'],out['analytic_error_margin'])
if __name__=='__main__':main()
