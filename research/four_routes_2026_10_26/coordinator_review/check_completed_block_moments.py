#!/usr/bin/env python3
"""Exact gates for the whole selected middle-block mixture theorem."""
from fractions import Fraction as F
from hashlib import sha256
from math import isqrt
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]


def exp_bounds(x, n=100):
    assert 0 <= x < n + 2
    term = F(1)
    total = term
    for k in range(1, n + 1):
        term *= x / k
        total += term
    tail = term * x / (n + 1) / (1 - x / (n + 2))
    return total, total + tail


def main():
    source = ROOT / 'research/push_2026_10_25/global/refined_L570_source.json'
    data = json.loads(source.read_text())
    theta, s, d = F(807, 800), F(117, 10), 12
    r = d / theta
    kappa = s / r
    assert kappa == F(31473, 32000)
    _, exp_hi = exp_bounds(570 * (theta - 1))
    exp_lo, _ = exp_bounds(570 * (1 - kappa))
    assert exp_hi < F(733, 5) and exp_lo > 10000
    c_upper = (F(733, 5) - 1) / (kappa - F(1, 10000))
    assert c_upper < F(1481, 10)
    t_upper = F(334, 50000)
    gate = t_upper * (1 + F(1481, 10))
    assert gate == F(248997, 250000) < 1
    rows = []
    scale = 10**60
    for piece in data['middle']['pieces']:
        x = int(piece['X'])
        weights = {key: F(value) for key, value in piece['local']['weights'].items()}
        # floor(sqrt(X)*scale) gives an upper bound for 1/sqrt(X).
        radial = F(scale, isqrt(x * scale**2))
        assert x * radial**2 >= 1
        w = weights
        z = (1 + (3*w['D'] + 2*w['S'] + w['vL'])*radial
             + (6*w['R'] + 3*w['vD'] + 2*w['vS'])*radial**2
             + (2*w['C'] + 6*w['vR'])*radial**3 + 2*w['vC']*radial**4)
        t = 1 - 1/z
        assert 0 < t <= t_upper, x
        rows.append(dict(X=x, completion_mass_upper=str(t), display=float(t)))
    assert len(rows) == 33
    result = dict(status='PASS_EXACT_WHOLE_COMPLETED_BLOCK_MOMENT_GATE',
                  density_endpoint=str(theta), effective_field_norm=str(r),
                  physical_72_norm=str(6*r), root_norm_used=str(s),
                  completion_mass_bound=str(t_upper), scalar_C_bound=str(F(1481, 10)),
                  gate_upper=str(gate), pieces=rows,
                  scope='Actual normalized middle reference only. No arbitrary-folded-law bound, new induction, or epsilon promotion.',
                  source_sha256={str(path.relative_to(ROOT)): sha256(path.read_bytes()).hexdigest()
                                 for path in (source, Path(__file__))})
    (HERE / 'completed_block_moments.json').write_text(json.dumps(result, indent=2) + '\n')
    print(result['status'], 'theta=', theta, 'gate=', gate)


if __name__ == '__main__':
    main()
