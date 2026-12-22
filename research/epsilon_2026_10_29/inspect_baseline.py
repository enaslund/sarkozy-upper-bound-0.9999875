#!/usr/bin/env python3
"""Export exact primitives of the existing complete construction; no new bound."""
from pathlib import Path
from fractions import Fraction as F
import importlib.util
import json
import sys

ROOT = Path(__file__).resolve().parents[2]
AREA = ROOT/'research/four_routes_2026_10_26'


def load():
    path = AREA/'coordinator_review/evaluate_histogram_density.py'
    spec = importlib.util.spec_from_file_location('current_author', path)
    author = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(author)
    design_path = AREA/'pricing/design_final.json'
    read = lambda p: json.loads(p.read_text())
    design = read(design_path)
    paths = {k: (design_path.parent/v).resolve() for k,v in design['inputs'].items()}
    source = read(paths['source'])
    case = author.R.BASE.make(source, read(paths['evidence']), paths['upper'],
                              read(paths['envelopes']), F(design['law_parameter']))
    prices=author.apply_prices(case, source)
    merge=author.apply_merge_prices(case, source)
    normalization = author.apply_norm_normalization(case, source)
    first=author.apply_first_normalization(case, source, normalization)
    sys.path.insert(0, str(AREA/'coordinator_review'))
    import upper_normalization
    upper=upper_normalization.install(case, author.R.I)
    case.astra_preparation=dict(new_prices=prices,new_merge_prices=merge,
        norm_normalization=normalization,first_normalization=first,upper_normalization=upper)
    return author, case, source, normalization


def encode(x):
    if isinstance(x, F): return str(x)
    if isinstance(x, dict): return {str(k): encode(v) for k,v in x.items()}
    if isinstance(x, (list, tuple)): return list(map(encode,x))
    return x


if __name__ == '__main__':
    author, case, source, normalization = load()
    result = {key: getattr(case,key) for key in
              ('a0','budget','totals','mid','rows','raw_rows','general','envelopes',
               'invariant_background_price','invariant_error_price')}
    target = Path(sys.argv[1])
    target.write_text(json.dumps(encode(result),indent=2)+'\n')
    print('Raw totals:', {k:float(v) for k,v in case.totals.items()})
    print('Outside:', {k:float(v) for k,v in case.mid.items()})
    print('First resource row:',encode(case.rows[0]))
