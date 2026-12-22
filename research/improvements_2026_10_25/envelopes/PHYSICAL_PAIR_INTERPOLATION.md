# Interpolating the physical unchanged root before the pair tilt

This is an improved bound for the same positive law
`mean_j(1+tH_j)^2 Gamma0`, not a new law.  All accepting support,
symmetry, marginal variance, range, positive norm and layer bounds are
unchanged at the same parameter `t`.  Let `Gamma0` be the mass-one old
physical root, and let `g0 r` be any proved full negative cap for it.
The finite collision-gap cap is eligible.

Fix rational `0<tau<=1`. Before normalizing the new tilt, write exactly

```
 Gamma0 mean_j(1+tH_j)^2
 = (1-tau) Gamma0
   + Gamma0 [tau + 2t mean_j H_j + t² mean_j H_j²].       (1)
```

The second summand need not be a positive measure. Its lower operator
bound follows from the three-block proof of FINITE_PAIR_GAP_CHAMBER.md,
which requires a positive scalar `S` block, not positivity of the entire
kernel. In that proof replace only

```
 s_plus  = tau + t² + 2tqr,
 s_minus = tau + t²(1-4q),
 C_weight = (tau+2t B_H+t² B_H²) D_old
              +[2t/(hr)+t²/(hq)] P_spike.               (2)
```

Every other linear and quadratic coefficient remains `2t` and `t²`.
For each chosen `Lambda`, retain the exact gate
`k=2t/Lambda<=s_minus`; all formulas for `G,D,B` and the positive
`S`-block elimination then hold verbatim. In particular no new
weighted-pin character estimate is being presumed.

Let `C_soft=G0+B0²/(G0-D0)` denote the resulting uniform normalized
soft lower price after endpoint substitution. The old raw scalar
normalizer is `c0>=1-eps`. It occurs only in the second summand of (1).
The full new tilt mass remains at least the SAME
`z=1+t²-2t hmean-t²e`. Therefore a full fixed-half negative coefficient is

```
 g_physical = [(1-tau) g0
                 +(C_soft/h+C_weight/r)/(1-eps)] / z.  (3)
```

This placement of normalizers is essential: the first term already
prices the mass-one physical old root. It must not be multiplied by a
new independent-half conditioning loss or old scalar-normalizer loss.
Both terms in the numerator are nonnegative upper bounds for possible
negative quadratic forms, so the same lower bound `z` may divide their
sum. Ordinary self-adjoint order, not a comparison of kernel entries,
justifies this addition.

The constant deletion in (2) is charged by `tau`, because the independent
kernel in the second summand has constant coefficient `tau`. For a
strict score quadruple its absolute weight is at most
`tau+2t B_H+t² B_H²`; the remaining two terms pay the exceptional pair
spikes as before. Consequently the physical deletion argument is valid
even when the second summand has signed entries.

The local-law worker independently reviewed (1)--(3) on2026-10-25,
including the signed second summand, once-only new normalization and
unchanged same-law restoration. All endpoint choices `tau,Lambda` are
fixed when passing from an endpoint to larger primes. The existing
positive-majorant and block-substitution argument therefore remains
valid. Native completion and complete scalar evaluation are separate.
