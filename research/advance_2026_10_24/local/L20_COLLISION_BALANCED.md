# Keep the mutually exclusive pinned orientations in the L20 collision sum

This improves the leading collision coefficient128 from
`L20_ZERO_COINCIDENCES.md` to96, without changing any law or using a
spectral projection. Its hypotheses and raw normalization are identical.

Fix an actual half `x=(a0,a1,b0,b1,c0,c1)`. For a core labelt define

```
F−(t)=(1−χ(b0−t))(1−χ(b1−t)),
F+(t)=(1+χ(b0−t))(1+χ(b1−t)).
```

The three labels are distinct, so each F is either0 or4 and their
supports are disjoint. Let `n−` and `n+` count the four core labels
where F− and F+ equal4. Then `n−+n+<=4`.

In the pinned-first proof, retain the actual incident soft weight
`w_i(x_j)` instead of replacing it by `2^r_i`. For surviving core-core
pins this weight is F− when the pinned second-half vertex is ana-label,
and F+ when it is ac-label. Every duplicate-pin countmg is zero on the
surviving pairs. Thus the two a-coordinate row charges are each
`4n−q`, and the two c-coordinate row charges are each `4n+q`.
The two isolated-coordinate row charges are

```
q[K(b0,c)+K(b1,c)] <=32q
```

each, since the four-edge cyclic indicator has values0 or16.
All these bounds hold pointwise in the first half. They therefore apply
inside every partial coincidence pattern of the original proof.

Put `x=4n−q`, `y=4n+q`; then `x+y<=16q`. The core subset polynomial,
including the internal K22 factor `2^e(B)`, is

```
F(x,y)=Σ_(a,c=0..2) binom(2,a)binom(2,c)2^(ac)x^a y^c
      =1+2s+s²+6z+8sz+16z²,
s=x+y, z=xy.
```

Every coefficient is nonnegative. Since `z<=s²/4` and `s<=16q`,

```
F(x,y)<=F(8q,8q).
```

Consequently the full positive subset completion is

```
P_bal(q)=(1+32q)² F(8q,8q)−1
 =96q+3712q²+81920q³+1245184q⁴
                         +12582912q⁵+67108864q⁶.       (1)
```

This proves the bound pointwise before taking the row supremum.
It does not assume that collision images or the orientation counts are
independent. Noninjective pin maps remain only a positive overcount.

For exactly one coincidence the ordered pin-degree histograms from the
preceding note do not depend on the pin image within its allowed group.
Therefore their weights can be summed first. The core contribution is
at most32q, while the pair contribution is at most64q. With the same
extension factors as before,

```
S_bal(q)=32q(1+E(3,12))²(1+E(4,12))³
       +64q(1+E(2,12))(1+E(3,12))²(1+E(4,12))²,
D_bal=[S_bal+U(P_bal−96q)]/L.                         (2)
```

Exactly-one strata and the multiple-stratum completion are disjoint.
Both terms in (2) are positive, and every coefficient after division
byq is monotone inq,r. The same actual half density denominatorL is
used. The collision kernel is symmetric, so Schur's test applies.

The root normalizer, invariant centering, negative cap and positive
completion are rebuilt from positive terms exactly as in the preceding
note, with D_bal substituted for D_zero. The root variance and the
physical graph are unchanged. This is a separate refinement; the128
checkpoint remains a valid upper bound.

Independent analytic review passed the pointwise incident weights,
orientation balancing, ordered single strata, exact positive completion,
and unchanged actual-law normalization. The finite checker independently
reconstructs the fifteen possible integer orientation-count pairs,
tests actual pinned weights at small primes, and re-evaluates the scalar
formula. At p19 it observes total incident charge96, so the pointwise
leading charge is not being reduced by an unrealizable orientation case.
