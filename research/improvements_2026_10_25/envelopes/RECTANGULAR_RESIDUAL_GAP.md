# A spectral-gap allocation of the pair-square remainder

This note proves an operator module on the **independent core/private
half**. It does not price a new physical root, its other cut, or a global
exponent. The linear tilt and all physical deletions remain separate.
Its purpose is to avoid charging the full norm of a square remainder to
the leading negative spectral space.

All Hilbert spaces below use probability measures. Let `U` be the uniform
injective directed `K_{2,2}` core `u=(a0,a1,c0,c1)`, and let `V` be the
uniform ordered distinct-pair space. The maps `F_a,F_c:V→U` pull back a
function to the first and last pair. They are isometries. Let

\[
 A(u;b)=K_u(b_0)K_u(b_1),\quad a=A1,\quad C=A-a\otimes1,
 \quad a_2=\|a\|_2,\quad a_\infty=\|a\|_\infty,
 \quad c=\|C\|.
\]

The inherited exact rectangle identities give
\[
 C1=C^*1=C^*a=0.                                      \tag{1}
\]
Write
\[
 M^2=\sup_u\int_V |C(u;b)|^2\,db.
\]
Here one may use `M²≤256 a_infty`, since the exact row square is
`256a(u)−a(u)²`. Every column square of `C` is constant and is therefore
at most `M²`. Square-affine changes and private-pair interchange act
transitively on `V`, and preserve the rectangle and the core measure.
The same symmetry gives
\[
 F_a^*M_{a^2}F_a=F_c^*M_{a^2}F_c=a_2^2 I.             \tag{2}
\]
Indeed the conditional expectation of `a(u)²` given either pair is an
invariant function of an ordered distinct pair, hence constant.

## 1. Exact reducing spaces of the old rectangle

For kernels `X,Y:V→U`, put
\[
 T[X,Y]((u,b),(u',b'))=X(u;b')Y(u';b).
\]
Then `T[X,Y]*=T[Y,X]` for real kernels. On `U⊗V` set
\[
 P_0=I_U\otimes J_V,\quad
 P_1=P_a\otimes Q_V,\quad P=P_0+P_1,\quad
 R=Q_a\otimes Q_V,\quad P_a=aa^*/a_2^2.               \tag{3}
\]
These are orthogonal projections. Expanding `T[A,A]` and using (1)
shows that `P,R` reduce it exactly. Its `R` block is `T[C,C]`, of norm
at most `c²`. On `P`, the rank/rank term is `aa*⊗J`; the two rank/centered
terms couple `a⊗V0` to `U⊗1` by `a_2 C` and its adjoint. In particular
all eigenvalues of size proportional to `r` lie in `P`, while the
complement has size `O(q)`.

## 2. The centered pair-square kernel

Let `q=1/p`, `r=√q`, and
\[
 \psi_b(s)=\chi(s-b_0)\chi(s-b_1),\qquad
 H(b,d)=r^{-1}\mathbb E_s\psi_b(s)\psi_d(s).
\]
On the full label space the raw map `W` satisfies
\[
 W^*W=qg_e Q+q^2J,
 \qquad g_e={1-2q-q^2\over1-q}.
\]
Consequently the entrywise square `H^{\circ2}` has the constant row sum
\[
 \sigma=(1-q)g_e^2+q^3
        =(1-2q)^2+{q(1-3q)^2\over1-q}.                \tag{4}
\]
Its centered part
\[
 L=H^{\circ2}-\sigma J
\]
is positive semidefinite and kills constants. The inherited auxiliary
diagonal/off-diagonal split gives
\[
 0\preceq L\preceq\rho I,\qquad
 \rho=q\left({4\over1-q}+2q\right).                  \tag{5}
\]
More explicitly, the constant auxiliary diagonal gives `(1−2q)²J`,
and the complementary Gram is positive with norm at most `rho`.
Subtracting its constant eigenvalue in (4) preserves positivity and
cannot increase its norm. All pair symmetries used above preserve `L`.

## 3. Three residual placements

Define the self-adjoint core and private residuals
\[
 E_c={1\over2}T[A,A]\circ\{L(a(u),c(u'))+L(c(u),a(u'))\},
 \qquad E_b=T[A,A]\circ L(b,b'),
\]
and their physical three-score average `E=(2E_c+E_b)/3`.
The following bounds hold:
\[
 P E P\succeq-\alpha P,\quad
 \|REP\|\le b,\quad \|RER\|\le\gamma,              \tag{6}
\]
where
\[
 \alpha={2\rho\over3}\max(a_2^2,c^2),\qquad
 \gamma=\rho M^2,
\]
\[
 b={\rho M\over3}
 \sqrt{(2a_2+c)^2+(a_2+2a_\infty c/a_2)^2}.          \tag{7}
\]
The proofs below retain the common auxiliary label throughout.

### Core placement

It suffices first to use `L(a(u),c(u'))`, then take the adjoint average.
The rank/rank term acts only in `P0` and has norm at most `rho a2²` by
(2). The `T[C,a⊗1]` term maps to `P0` and annihilates both `P0` and `P1`:
the former assertion uses `C1=0`, and the latter uses (2) followed by
`L1=0`. Thus it is solely an `R→P0` term. Its squared Gram is
\[
 a_2^2(CC^*)\circ(F_aL^2F_a^*)
 \preceq a_2^2\rho^2(CC^*)\circ(F_aF_a^*).
\]
The final operator is a direct integral over the pair fibers; each
fiber norm is at most its trace, bounded by `M²`. Its norm is therefore
at most `a2 rho M`. The adjoint gives the reverse block.

For the centered/centered term, `P0` is annihilated on both sides.
Writing `B_a=F_a^*M_a C` and `B_c=F_c^*M_a C`, the `P1` compression is
`B_a^*LB_c/a2²`, of norm at most `rho c²`, since (2) implies
`||B_a||,||B_c||≤a2 c`.

On input `a⊗g/a2`, the full output is
\[
 (Cg)(u)\,D(a(u);b)/a_2,
 \qquad D=L F_c^*M_a C.
\]
The squared row norm of `D` is constant on the pair space by the same
transitive symmetries. It is at most `rho² a_infty² M²` by its
Hilbert--Schmidt norm. Thus this block has norm at most
`rho a_infty M c/a2`.

Finally factor `L=L^{1/2}L^{1/2}` and form the two product syntheses
`C(u;b)(F_a L^{1/2})(u;s)` and its `c` analogue. Their squared Grams are
bounded by `rho(CC*)◦(F_aF_a*)` and its analogue, of norm at most
`rho M²`. The exact private-coordinate swap between these syntheses
therefore bounds the whole centered/centered term by `rho M²`.
No arbitrary-kernel Schur-multiplier estimate is used.

### Private placement

The rank/rank term is `aa*⊗L`, positive and supported in `P1`.
The rank/centered term couples only `P1` and `R`; its norm is at most
`a2 rho M`, because its squared Gram is
`(C*C)◦L²≤rho²(C*C)◦I`, whose diagonal is the constant column square.

The centered/centered term kills `P1`. Its `P0` compression is
`CLC*`, hence positive. On input `f⊗1` its output is
`(CL)(u;b)(C*f)(b)`. The column square of `CL` is constant and at most
`rho² M²`, so this block has norm at most `rho M c`. Factoring `L` on
the private side gives the full norm bound `rho M²` exactly as above.

### Combining the blocks

The private `P-P` compression is positive. The core `P0` and `P1`
compressions are separate, giving `alpha`. The `R←P0` block of the
three-score average has norm at most `rho M(2a2+c)/3`; its `R←P1`
block has norm at most `rho M(a2+2a_infty c/a2)/3`. The square root of
the sum of their squared bounds proves (7).

## 4. The gap consequence and its limits

Suppose a separate self-adjoint operator `D` reduces `P,R`, with
`D|P≥−gP`, `D|R≥−dR`. If `g+alpha>d+gamma`, then
\[
 D+E\succeq-
 \left(g+\alpha+{b^2\over g+\alpha-d-\gamma}\right)I. \tag{8}
\]
This is the elementary two-block Schur bound. A nonzero additional
off-diagonal term may instead be included in `b`; no cancellation is
presumed.

As `p→∞`, `a2,a_infty→1`, `M≤16+o(1)`, and `c=O(r)`. Hence
`alpha≤(8/3+o(1))q`, `b≤(64√5/3+o(1))q`, and
`gamma≤(1024+o(1))q`. A gap of order `r` therefore charges the large
complementary square remainder quadratically, whereas a direct triangle
bound spends `1024q` on the leading negative block.

This lemma alone does **not** assert that the physically tilted root
has a usable early-prime bound. Its linear score has extra `P-R`
blocks, its leading `P` compression needs pricing, and the independent
half and global injectivity corrections must still be paid. Those
obligations cannot be removed by applying (8) to the old root alone.

## Review and replay

The local-law worker independently checked (1)--(8), including the
conditional projection normalization and the two distinct `P-R` columns,
and reported analytical PASS on 2026-10-25. The companion runner checks
the pair Gram and constant row identities exactly, tests all blocks in
nonconstant rational finite models, and evaluates (8) against the archived
rectangle intervals. Its floating matrix eigenvalues are diagnostics;
the operator proof above supplies the uniform inequalities.

```
OPENBLAS_NUM_THREADS=1 /tmp/sarkozy-handoff-venv/bin/python \
  research/improvements_2026_10_25/envelopes/check_rectangular_residual_gap.py \
  --output /tmp/rectangular-residual-gap-review.json
```

At `X=2^24` the squared-only soft gap charge divided by `r` is below
`0.000664`, compared with a direct complementary norm charge above
`0.251`. This comparison concerns the isolated square module, not a
physical-root or epsilon improvement.
