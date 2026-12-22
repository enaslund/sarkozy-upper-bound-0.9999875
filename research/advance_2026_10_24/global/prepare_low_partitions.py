#!/usr/bin/env python3
"""Extend authenticated exact prime blocks below the historical cutoff.

The new finite prefix counts are discovered with a dense sieve and
independently checked by the unchanged segmented integer C++ verifier.
All upper logarithms use the retained rational atanh certificate.
"""
from pathlib import Path
from fractions import Fraction as F
from math import isqrt
from bisect import bisect_left
import argparse,csv,hashlib,importlib.util,json,subprocess,sys,tempfile
sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[2]
OLD=ROOT/'research/roadmap_2026_10_18/item06'
spec=importlib.util.spec_from_file_location('advance_authenticated_logs',OLD/'prepare_exact_block_inputs.py')
LOG=importlib.util.module_from_spec(spec);spec.loader.exec_module(LOG)
def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()

if __name__=='__main__':
 p=argparse.ArgumentParser(description=__doc__)
 p.add_argument('--output',type=Path,required=True)
 p.add_argument('--budgets',type=int,nargs='+',default=[550,575,600,625,650])
 p.add_argument('--cuts',type=int,nargs='+',default=[2**20,2**21,2**22,2**23,11863284])
 args=p.parse_args();area=args.output.resolve();area.mkdir(parents=True,exist_ok=True)
 first=min(args.cuts);oldfirst=2**24
 assert 2**20<=first<oldfirst and all(first<=c<oldfirst and c%2==0 for c in args.cuts)
 assert all(400<L<=650 for L in args.budgets)and len(set(args.budgets))==len(args.budgets)
 composite=bytearray(oldfirst);composite[:2]=b'\1\1'
 for prime in range(2,isqrt(oldfirst-1)+1):
  if not composite[prime]:
   start=prime*prime;count=(oldfirst-1-start)//prime+1
   composite[start::prime]=b'\1'*count
 classes={j:[n for n in range(first+j-(first%4),oldfirst,4)if n>=first and not composite[n]]for j in(1,3)}
 bins=[];lo=first
 while lo<oldfirst:
  hi=min(oldfirst,2*((lo*1001//1000+1)//2))
  assert hi>lo
  lower,upper=LOG.log_bounds(hi);cap=LOG.ceil_fraction(upper*2**40)
  assert upper-lower<F(1,2**100)and F(cap,2**40)>=upper
  bins.append([lo,hi,*[bisect_left(classes[j],hi)-bisect_left(classes[j],lo)for j in(1,3)],cap])
  lo=hi
 oldbins=list(csv.reader((OLD/'exact_block_bins.csv').open()))
 binpath=area/'exact_block_bins.csv'
 with binpath.open('w')as f:
  writer=csv.writer(f,lineterminator='\n');writer.writerow(oldbins[0]);writer.writerows(bins);writer.writerows(oldbins[1:])
 oldmeta=HERE/'partitions/exact_block_inputs.json';metadata=json.loads(oldmeta.read_text())
 metadata.update(status='PASS_AUTHENTICATED_EXTENDED_LOW_PRIME_INPUTS',first=first,
  mandatory_cuts=sorted(set(metadata['mandatory_cuts'])|set(args.cuts)),
  lower_prefix=dict(stop=oldfirst,bins=len(bins),class_counts={str(j):len(classes[j])for j in classes},
                    independent_replay='Unchanged segmented C++ sieve checks every bin and every actual block budget.'))
 parts=area/'exact_block_parts.csv'
 with parts.open('w')as f:
  writer=csv.writer(f,lineterminator='\n');writer.writerow(['lo','hi']);writer.writerows(zip(metadata['mandatory_cuts'],metadata['mandatory_cuts'][1:]))
 budgets=area/'exact_block_budgets.txt';budgets.write_text(''.join(str(L*2**40)+'\n'for L in args.budgets))
 metadata['budgets']=[dict(c_star=str(F(1,144*L)),a_star=str(F(1,2*L)),budget=str(L),budget_integer_2pow40=L*2**40)for L in args.budgets]
 paths=[Path(__file__),Path(LOG.__file__),OLD/'exact_block_starts.cpp',OLD/'exact_block_bins.csv',oldmeta,binpath,parts,budgets]
 metadata['source_sha256']={str(x.relative_to(ROOT)):sha(x)for x in paths}
 (area/'exact_block_inputs.json').write_text(json.dumps(metadata,indent=2)+'\n')
 with tempfile.TemporaryDirectory(prefix='advance-low-blocks-')as temp:
  exe=Path(temp)/'blocks'
  subprocess.run(['g++','-O3','-std=c++17','-pthread',str(OLD/'exact_block_starts.cpp'),'-o',str(exe)],check=True)
  with (area/'exact_block_run.json').open('w')as f:
   subprocess.run([str(exe),str(binpath),str(parts),str(budgets),str(area/'exact_block_histogram.csv'),str(area/'exact_block_counts.csv')],stdout=f,check=True)
 result=json.loads((area/'exact_block_run.json').read_text())
 assert result['status']=='PASS_EXACT_PRIME_BLOCK_STARTS'
 for row,L in zip(result['budgets'],args.budgets):
  assert row['log_budget_integer']==L*2**40 and row['max_used_log_integer']<=L*2**40
 print('PASS_EXTENDED_LOW_EXACT_BLOCK_PARTITIONS',first,len(metadata['mandatory_cuts'])-1,args.budgets,flush=True)
