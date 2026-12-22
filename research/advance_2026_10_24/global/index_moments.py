#!/usr/bin/env python3
"""Dispatch exact prime moments to an explicitly certified cutoff table."""
from pathlib import Path
from functools import lru_cache
import importlib.util,json,sys
sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[2]
PATH=ROOT/'research/continuation_2026_10_24/global/prime_moments.py'
spec=importlib.util.spec_from_file_location('advance_exact_prime_moments',PATH)
M=importlib.util.module_from_spec(spec);spec.loader.exec_module(M)

@lru_cache(None)
def low_table():
    record=json.loads((HERE/'low_domain/prime_moments.json').read_text())
    assert record['status']=='PASS'and record['source_sha256']==M.source_hashes()
    assert min(row['Q']for row in record['rows'])==2**20
    return record

@lru_cache(None)
def table_path(Q):
    for path in (PATH.with_suffix('.json'),HERE/'low_domain/prime_moments.json',
                 HERE/'refined_Q_prime_moments.json'):
        if path.exists():
            record=json.loads(path.read_text())
            if any(row['Q']==Q for row in record['rows']):
                assert record['status']=='PASS' and record['source_sha256']==M.source_hashes()
                return path
    raise ValueError('No authenticated prime-moment cutoff '+str(Q))

@lru_cache(None)
def table(Q):
    return json.loads(table_path(Q).read_text())

def moment(a,Q,K=1000000,record=None):
    assert Q>=2**20
    if record is None:record=table(Q)
    return M.moment(a,Q,K,record)
