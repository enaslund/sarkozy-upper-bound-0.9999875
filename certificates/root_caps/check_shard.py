#!/usr/bin/env python3
"""Run the audit's independent Checker with fail-closed, bounded-memory gates.

All node, class, SCC, cover, exponent and signature checks are inherited
unchanged from checker.py. Only its CLI, final status, and histogram reader
are replaced. Each task states its exact expected class selection.
"""
import argparse
import hashlib
import re
import json
from pathlib import Path
import sys
import time

if not __debug__:
    raise RuntimeError('Certificate replay requires Python without -O')
from check_tree import Checker

def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--graph', required=True)
    ap.add_argument('--order-file', required=True)
    ap.add_argument('--histogram', required=True)
    ap.add_argument('--selection', required=True)
    ap.add_argument('--out', required=True)
    a = ap.parse_args()
    a.dmax = 20
    a.class_order = 'index'
    a.exhaustive = a.complement = a.allow_mult10 = False
    a.save_vals = a.factors = a.class_costs = None
    start = time.monotonic()
    expected = [int(x) for x in Path(a.selection).read_text().split()]
    if len(expected) != len(set(expected)):
        raise ValueError('duplicate expected class')
    checker = Checker(a)
    checker.run(sys.stdin)
    if checker.stats['failures'] or checker.failures:
        raise RuntimeError(checker.failures)
    if checker.class_seen != set(expected):
        raise RuntimeError('exact expected class coverage failed')
    if getattr(checker, 'trailer', None) is None:
        raise RuntimeError('missing completed producer trailer')
    leaves = sum(checker.hist.values())
    nr = len(checker.hist)
    if checker.stats['excluded_leaves'] or checker.stats['exponent_conservative']:
        raise ValueError('Unexpected leaf or exponent')
    if checker.stats['internal_nodes'] != leaves - len(expected):
        raise ValueError('Incomplete binary forest')
    trailer = re.fullmatch(r'Z classes=(\d+) nodes=(\d+) leaves=(\d+)', checker.trailer)
    if not trailer or tuple(map(int, trailer.groups())) != (
            len(checker.classes), checker.stats['internal_nodes'] + leaves, leaves):
        raise ValueError('Tree trailer counters')
    raw_rows = 0
    with open(a.histogram) as f:
        header = json.loads(f.readline().split('"rows":[')[0] + '"rows":null}')
        if (header['n'], header['m'], header['DD']) != (checker.n, checker.m, 80):
            raise RuntimeError('histogram header differs from graph')
        for line in f:
            line = line.strip().rstrip(',')
            if line.startswith(','):
                line = line[1:]
            if not line.startswith('['):
                continue
            k, ex, mult, count, sig = json.loads(line)
            key = (k, ex, mult, tuple(tuple(z) for z in sig))
            if checker.hist.pop(key, None) != count:
                raise RuntimeError('fresh C++ histogram differs from checked leaf signatures')
            raw_rows += 1
    if checker.hist or raw_rows != nr:
        raise RuntimeError('incomplete histogram comparison')
    result = dict(status='PASS_ALL_SELECTED_CLASSES_AND_LEAVES',
        stats=dict(checker.stats), exact_expected_classes=len(expected),
        classes_total=len(checker.classes), all_expected_classes_once=True,
        leaf_total=leaves, histogram_rows=nr, histogram_equal=True,
        histogram_sha256=sha(a.histogram), selection_sha256=sha(a.selection),
        params=checker.params, trailer=checker.trailer, max_s=checker.max_s,
        seconds=time.monotonic()-start)
    Path(a.out).write_text(json.dumps(result, indent=1)+'\n')
    print(json.dumps({k: result[k] for k in ('status','exact_expected_classes','leaf_total','seconds')}), flush=True)

if __name__ == '__main__':
    main()
