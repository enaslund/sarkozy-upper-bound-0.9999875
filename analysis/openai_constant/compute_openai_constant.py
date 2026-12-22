#!/usr/bin/env python3
"""Quantify a displayed parameter choice in the OpenAI preprint's argument.

Reference: "A power saving for square-difference-free sets" (OpenAI, 2026-09-24),
literature/paper.pdf.  Equation numbers below refer to that paper.

The integer parameters d and e0 are computed exactly. Logarithms and the
resulting tower description use numerical and asymptotic approximations; the
prime product in M0 is not evaluated. This script is not an interval certificate
or an optimization of all choices in the original framework. We keep the
dominant term 96*e0 symbolic because e0 has 5782 decimal digits.

Usage:  python3 -I compute_openai_constant.py [--json OUT.json]
Only the Python standard library is used.
"""

from __future__ import annotations

import argparse
import json
import sys
from decimal import Decimal, getcontext
from fractions import Fraction
from math import comb, factorial

getcontext().prec = 80
sys.set_int_max_str_digits(0)
D = Decimal
LN2 = D(2).ln()


def log2_int(x: int) -> Decimal:
    """log2 of a positive integer, to ~70 significant digits."""
    if x <= 0:
        raise ValueError
    L = x.bit_length()
    shift = max(L - 240, 0)
    top = x >> shift  # keeps 240 leading bits
    return D(shift) + D(top).ln() / LN2


def log10_int(x: int) -> Decimal:
    return log2_int(x) * LN2 / D(10).ln()


def main() -> dict:
    # ---- fixed parameters (3.1) and Section 3 ------------------------------------
    h, t0 = 24, 80
    ell = 2 * t0 + 1                      # 161 blocks
    K = factorial(h)                      # |Pi| = 24!
    r = K // 2                            # r = K/2
    d = K**ell                            # tuple size d = (24!)^161
    n = d // 2
    delta = Fraction(1, 10 * h * h)       # delta = 1/(10 h^2) = 1/5760
    binom_h2 = comb(h, 2)                 # 276

    # log B = d (t0+1) binom(h,2) delta / 2   (3.8)
    logB_over_d = Fraction(t0 + 1) * binom_h2 * delta / 2   # = 1.940625
    log2B = D(d) * D(logB_over_d.numerator) / D(logB_over_d.denominator) / LN2

    # kappa = (9/10) delta^(h-1), lambda = (e^kappa - 1)^n, c_* = lambda m_{t0+1}^{-n}
    kappa = D(9) / D(10) * (D(1) / D(5760)) ** (h - 1)
    log2_expm1_kappa = (kappa + kappa**2 / 2 + kappa**3 / 6).ln() / LN2   # e^k - 1, k ~ 1e-87
    log2r = log2_int(r)
    # log2 c_* = n log2(e^k-1) - n (t0+1) log2 r
    log2_cstar = D(n) * log2_expm1_kappa - D(n) * (t0 + 1) * log2r
    # C_* = (32 d^2)^(1/4) B^2      (Lemma 3.4)
    log2_Cstar = (D(5) + 2 * log2_int(d)) / 4 + 2 * log2B
    # P_ref = (C_* r^n / c_*)^16   (3.16)
    log2_Pref = 16 * (log2_Cstar + D(n) * log2r - log2_cstar)

    # ---- the leading list graph G_emptyset ----------------------------------------
    # out-degree of each vertex: words w with w_a = v_a c in at least 81 of 161 blocks
    Delta = sum(comb(ell, j) * (K - 1) ** (ell - j) for j in range(t0 + 1, ell + 1))
    e0 = d * Delta
    log2e0 = log2_int(e0)

    # c0 = 2^(-e0-1); P_mass = (2^(e0+1) e0)^2   (3.19)
    log2_Pmass_minus_2e0 = 2 + 2 * log2e0           # log2 P_mass = 2 e0 + this
    # C_exc = c0^{-1} binom(ell,81) B  (3.22); threshold C_exc^(16/17)
    log2_Cexc_minus_e0 = 1 + log2_int(comb(ell, t0 + 1)) + log2B
    # Lemma 3.6: C_lead = c0^{-1} (2^(e0+1) + 2^(2e0+2)) sqrt(32 e0)
    #   log2 C_lead = 3 e0 + 5.5 + 0.5 log2 e0 + log2(1 + 2^(-e0-1))
    log2_Clead_minus_3e0 = D("5.5") + log2e0 / 2
    # C_mix = 2^ell B / c0 ; log2 C_mix = e0 + 162 + log2 B   (negligible vs C_lead)
    log2_Cmix_minus_e0 = D(ell + 1) + log2B
    # P >= C_cond^32 where C_cond = C_lead + C_mix
    log2_P_minus_96e0 = 32 * log2_Clead_minus_3e0      # = 176 + 16 log2 e0

    # sanity: the conditional-mixing threshold dominates all others by a huge margin
    assert log2_Pref < D(e0)              # Pref < 2^e0
    assert log2_Cexc_minus_e0 < D(e0)     # C_exc < 2^(2 e0)
    assert log2_Cmix_minus_e0 < D(e0)  # C_mix / C_lead < 2^(-e0)

    # ---- the analytic exponents (6.1), (7.3) ---------------------------------------
    beta = Fraction(1, 10**5)
    gamma = Fraction(1, 64)
    tau = beta * gamma / (1000 * (d + 1))
    sigma0 = gamma * tau / 4
    log10_sigma0_over_2d = log10_int(sigma0.denominator * 2 * d) * -1 + log10_int(sigma0.numerator)

    # ---- M0, rho, a0, c --------------------------------------------------------------
    # M0 = 8 prod_{3<=p<P} p  => ln M0 = ln 4 + theta(P-1) = P (1 + O(1/log^3 P)).
    # Lemma 8.1: rho >= M0^(-23).  (9.13): a0 = min{1/4, sigma0/2, log(1/r)/(4 log M0)},
    # r = 1 - 3 rho/4.  With rho = M0^(-23) the third entry is the minimum, and
    #   log2(1/c) = 23 log2 M0 + log2 d + log2(16/3) + log2 ln M0 + o(1),
    #   X := log2 log2 (1/c) = log2 P + log2(23/ln 2) + o(1).
    log2_23_over_ln2 = (D(23) / LN2).ln() / LN2
    X_minus_96e0 = log2_P_minus_96e0 + log2_23_over_ln2

    # Variant with the exact proportion rho (formula (C6) of the archives):
    #   log2(1/rho) = 24 pi(P) + 24 log2(e^gamma ln P) + O(1), pi(P) ~ P/ln P, so
    #   X_exact = log2 P + log2 24 - log2 ln P + o(1)
    #           = 96 e0 + 176 + 16 log2 e0 + log2 24 - log2(ln2 * (96 e0 + ...)) + o(1)
    log2_96 = D(96).ln() / LN2
    X_exact_minus_96e0 = (log2_P_minus_96e0 + D(24).ln() / LN2
                          - (LN2.ln() / LN2) - log2_96 - log2e0)

    # decimal tower: log10 log10 log10 (1/c) = log10(X log10 2 + log10 log10 2)
    log10X = (log2_96 + log2e0) * LN2 / D(10).ln()        # log10(96 e0); corrections ~1e-5779
    log10log10_2 = (D(2).ln() / D(10).ln()).ln() / D(10).ln()
    triple_log10 = log10X + log10log10_2                   # log10(X log10 2), up to 1e-5779

    e0_str = str(e0)
    result = {
        "K=24!": K,
        "d_digits": len(str(d)),
        "log10_d": str(log10_int(d))[:40],
        "Delta_digits": len(str(Delta)),
        "log10_Delta": str(log10_int(Delta))[:40],
        "e0_digits": len(e0_str),
        "e0_leading_digits": e0_str[:30],
        "e0_trailing_digits": e0_str[-30:],
        "log10_e0": str(log10_int(e0))[:40],
        "log2_e0": str(log2e0)[:40],
        "log2_Pref_over_e0_lt": "Pref < 2^e0 (checked)",
        "log2_Pmass": "2*e0 + " + str(log2_Pmass_minus_2e0)[:30],
        "log2_Cexc": "e0 + " + format(log2_Cexc_minus_e0, ".12E"),
        "log2_B": format(log2B, ".12E"),
        "log2_Clead": "3*e0 + " + str(log2_Clead_minus_3e0)[:30],
        "log2_P": "96*e0 + " + str(log2_P_minus_96e0)[:30],
        "log2_Pref": format(log2_Pref, ".12E"),
        "log10_(sigma0/(2d))": str(log10_sigma0_over_2d)[:30],
        "X=log2log2(1/c) using rho>=M0^-23": "96*e0 + " + str(X_minus_96e0)[:30],
        "X using exact rho": "96*e0 + " + str(X_exact_minus_96e0)[:30],
        "log10(X)": str(log10X)[:30],
        "log10log10log10(1/c)": str(triple_log10)[:30],
    }
    return result


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--json", help="write results to this JSON file")
    args = ap.parse_args()
    res = main()
    for k, v in res.items():
        print(f"{k:40s} {v}")
    if args.json:
        with open(args.json, "w") as fh:
            json.dump({k: (str(v) if isinstance(v, int) else v) for k, v in res.items()}, fh, indent=2)
