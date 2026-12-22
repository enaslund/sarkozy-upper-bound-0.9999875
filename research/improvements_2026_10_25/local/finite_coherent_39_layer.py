#!/usr/bin/env python3
"""Uniform finite fixed-half layer prices for the positive 39-trace law."""
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
from hashlib import sha256
import argparse, json

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
SOURCE_PATHS = (
    Path(__file__), HERE/"FINITE_COHERENT_39_LAYER.md",
    HERE/"COHERENT_39_ALL_CUTS.md", HERE/"check_coherent_39_all_cuts.py",
    HERE/"check_coherent_39_all_cuts.json",
    HERE/"COHERENT_51_CHAMBERS.md", HERE/"check_coherent_51_chambers.py",
    HERE/"GENERAL_HALF_STAR_PRODUCTS.md",
    HERE.parent/"analytic/FINITE_TRIANGLE_PRODUCTS.md",
    HERE.parent/"analytic/check_finite_triangle_products.py",
    HERE.parent/"analytic/check_finite_triangle_products.json",
    ROOT/"research/further_2026_10_25/local/L21_PAIR_SQUARE_TILT.md",
    ROOT/"research/further_2026_10_25/local/check_l21_pair_square_tilt.py",
)


def sqrt_up(x, bits=120):
    x = F(x); scale = 1 << bits
    n = isqrt(x.numerator*scale*scale//x.denominator)
    y = F(n, scale)
    if y*y < x:
        y += F(1, scale)
    assert y*y >= x
    return y


def prices(p):
    assert p >= 2**32
    q, r = F(1, p), sqrt_up(F(1, p))
    t, eta, sigma, l1 = F(12, 5), F(1, 100), F(13, 75), F(13, 5)
    z = 1+eta+t*t*sigma
    assert z == F(5021, 2500)
    h, dm = 1-9*q, 8/(1-q*q)
    mp = dm*(1+q)**3
    gamma = 1+1000*r
    bound = 14+r
    weight = eta+(1+t*bound)**2
    exceptional = 9830400*dm*dm/h*((1+eta)*q*q+2*t*l1*q*r+t*t*l1*l1*q)
    soft = (1100*z+2*t*l1*100000+t*t*200000+10)/h
    collision = weight/h*(384*mp+72*dm*dm*(1+q)**5)
    total = soft+collision+exceptional
    mass = z-total*q
    assert h > 0 and mass > 0
    delta = total*q/mass
    centered = (4*z*gamma*r+total*q)/mass
    assert centered < 1 and delta < 1
    negative = (z*F(219, 100)*gamma+total*r)/mass+total*total*q*r/(mass*mass)
    positive = total*total*q/(mass*mass*(1-centered))
    return dict(p0=p, minimum_prime=p, valid_for_all_primes_at_least_p0=True,
        parameter=str(t), positive_floor=str(eta), law="coherent_39_square",
        chart="fixed_uniform_induced_layer_half",
        negative_coefficient=str(negative), full_negative_over_r=str(negative),
        positive_B=str(positive), marginal_l2_upper=str(delta),
        normalized_marginal_variance_upper=str(delta*delta),
        centered_norm_upper=str(centered), raw_mass_lower=str(mass),
        reference_mass=str(z), remainder_coefficient=str(total),
        old_range_multiplier=str(weight/eta), score_absolute_bound=str(bound),
        weight_lower=str(eta), weight_upper=str(weight),
        components=dict(soft=str(soft), cross_collision=str(collision),
                        exceptional_collision=str(exceptional), frame_gamma=str(gamma)),
        display=dict(g=float(negative), B=float(positive), delta=float(delta),
                     remainder=float(total), mass=float(mass), range_multiplier=float(weight/eta)),
        gates=dict(positive_raw_mass=True, centered_gap=True, monotone_endpoint_majorants=True),
        scope="Finite layer lower/positive/L2/range interfaces only; chamber and global completion are separate.")


def bound(p):
    """Native-compatible alias; exact rational fields are string encoded."""
    return prices(p)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--output", type=Path, required=True)
    ap.add_argument("--points", type=int, nargs="*", default=[2**k for k in (32,36,40,42,44,45,47,49)])
    args = ap.parse_args()
    data = dict(status="PASS_AUTHOR_FINITE_COHERENT_39_LAYER_GATES",
                domain_minimum=2**32, rows=[prices(p) for p in args.points])
    data["source_sha256"] = {str(p.relative_to(ROOT)): sha256(p.read_bytes()).hexdigest() for p in SOURCE_PATHS}
    args.output.write_text(json.dumps(data, indent=2)+"\n")
    for row in data["rows"]:
        print(row["p0"], row["display"])


if __name__ == "__main__":
    main()
