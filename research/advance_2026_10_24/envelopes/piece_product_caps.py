#!/usr/bin/env python3
"""Authenticated per-piece upper bounds for the selected product logarithm.

This consumes the exact partition already used for the price/start ledgers.
It changes no physical block, chosen price, or reference-law coefficient.
"""
from collections import defaultdict
from fractions import Fraction as F
from pathlib import Path
import argparse
import csv
import hashlib
import json
import sys
sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
sys.path.insert(0,str(ROOT/'research/push_2026_10_24/tools'))
from prime_envelope import exp


def resolve(name):
    p=Path(name)
    return p if p.is_absolute() else ROOT/p


def canonical(path):
    path=Path(path).resolve()
    try:return str(path.relative_to(ROOT))
    except ValueError:return str(path)


def piece_log_caps(source,evidence):
    meta=source['exact_log_budget_middle']
    portfolio=next(p for p in evidence['portfolios']if p['budget_id']==meta['budget_id'])
    L=F(meta['actual_partition_budget'])
    assert F(portfolio['actual_partition_budget'])==L
    histogram=resolve(meta['histogram'])
    assert hashlib.sha256(histogram.read_bytes()).hexdigest()==meta['histogram_sha256']
    runpath=resolve(meta['partition_run']);run=json.loads(runpath.read_text())
    assert run['status']=='PASS_EXACT_PRIME_BLOCK_STARTS'
    logbits,pricebits=int(run['log_bits']),int(run['price_bits'])
    budget_integer=run['budgets'][meta['budget_id']]['log_budget_integer']
    assert F(budget_integer,2**logbits)==L
    assert run['budgets'][meta['budget_id']]['max_used_log_integer']<=budget_integer
    counts=defaultdict(int);maxbucket=defaultdict(int)
    with histogram.open()as stream:
        for row in csv.DictReader(stream):
            if int(row['budget_id'])!=meta['budget_id']:continue
            part,bucket,count=(int(row[k])for k in('part_id','price_bucket','blocks'))
            assert 0<bucket<=2**pricebits and count>0
            counts[part]+=count;maxbucket[part]=max(maxbucket[part],bucket)
    pieces=source['middle']['pieces'];bands=portfolio['bands']
    assert len(pieces)==len(bands)
    result=[];used=set()
    for piece,band in zip(pieces,bands):
        X,Y=int(piece['X']),int(piece['Y'])
        assert (X,Y)==(band['X'],band['Y'])
        finite=F(0)
        for part in band['finite_parts']:
            j=int(part['part_id']);assert j not in used
            used.add(j);assert counts[j]==part['blocks']
            finite=max(finite,F(maxbucket[j],2**pricebits)*L)
        analytic=F(0)
        if band['analytic']:
            # All degree ledgers describe the same physical partition.
            first=band['analytic'][0]
            for row in band['analytic']:
                assert row['cells']==first['cells'] and row['runs']==first['runs']
                assert row['product_log_upper']==first['product_log_upper']
                analytic=max(analytic,F(row['product_log_upper']['hi']))
        length=max(finite,analytic)
        assert 0<length<=L
        result.append(dict(X=X,Y=Y,finite_log_cap=str(finite),
            analytic_log_cap=str(analytic),log_cap=str(length)))
    # A source can begin above the smallest partition cut; unselected
    # histogram parts are intentionally not made restoration premises.
    return dict(status='PASS_AUTHENTICATED_PIECE_PRODUCT_CAPS',budget=str(L),
        budget_id=meta['budget_id'],rows=result,
        source_sha256={canonical(p):hashlib.sha256(p.read_bytes()).hexdigest()
            for p in(Path(__file__),histogram,runpath,
                ROOT/'research/roadmap_2026_10_18/item06/exact_block_starts.cpp')})


def caps_at(source,evidence,anchor):
    record=piece_log_caps(source,evidence)
    return [exp(2*F(anchor)*F(r['log_cap']))for r in record['rows']],record


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--source',type=Path,required=True)
    ap.add_argument('--evidence',type=Path,required=True)
    ap.add_argument('--anchor',required=True)
    ap.add_argument('--output',type=Path,required=True)
    args=ap.parse_args()
    source=json.loads(args.source.read_text());evidence=json.loads(args.evidence.read_text())
    caps,record=caps_at(source,evidence,args.anchor)
    record['anchor']=args.anchor
    for row,cap in zip(record['rows'],caps):row['C']=cap.record()
    for path in(args.source,args.evidence):
        record['source_sha256'][canonical(path)]=hashlib.sha256(path.read_bytes()).hexdigest()
    args.output.write_text(json.dumps(record,indent=2)+'\n')
    print(record['status'],len(caps),'pieces',flush=True)
