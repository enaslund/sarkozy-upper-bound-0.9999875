# Exact actual-pair identities for the pure paired construction

These improvements use the same old actual marginal `m=g0 nu_F`. The
completed October 24 checkpoint is unchanged. They apply uniformly for
`p=3 mod4`, `p>=2^24`, and are parameterized by the minimum prime `Q`.

Write `d=(p-1)/2`, `k=(p-3)/4`, and `e_ab=1[a -> b]`. Up to a common
normalizing factor the actual triple weight is

    1[x0 -> x2] * (d-1-e_01-e_12)

on injective triples. This is the exact old marginal formula already proved
in `lem:record:mixture-fibres(a)`.

## Exact two-coordinate marginals

Fix `(x1,x2)=(a,b)` and put `j=1[a->b]`. There are `d-j` possible
predecessors `x0` of `b`, and exactly `k` of them also precede `a`.
The total weight is therefore

    (d-1-j)(d-j)-k.

At `j=0,1` its two values are `(d-1)(d-1/2)` and
`(d-1)(d-5/2)`. Normalization gives the exact pair law

\[
 m_{12}(a,b)=\frac{1-\mu\chi(b-a)}{p(p-1)},\qquad
 \mu=\frac2{p-4},\qquad a\ne b.
\]

The same formula holds for `m01`. For `m02`, summing the two edge indicators
over the remaining label gives a constant independent of the directed pair.
Thus `m02` is exactly uniform on `a -> b`. In particular the singleton
angles in the **actual** marginal are

\[
 A=\rho(H_0,H_2)=\frac{\sqrt{p+1}}{p-1},\qquad
 B=\rho(H_0,H_1)=\rho(H_1,H_2)
   =\frac{\sqrt{1+p\mu^2}}{p-1}.
\]

No density-perturbation allowance is necessary in these identities.

## The two-label star has actual norm at most r

Let `W f=-E_t[chi(t-x1)chi(t-x2)+1/p] f(t)` on mean-zero label inputs.
Its kernel is symmetric in the output labels. Products of two such kernels
are still symmetric, so the antisymmetric part of `m12` integrates to zero.
Consequently its actual Gram is **exactly** the same as its uniform
distinct-pair Gram:

\[
 W_m^*W_m=q\frac{1-2q-q^2}{1-q}I\preceq qI.
\]

Both pure F arms therefore have norm at most `r`; the checkpoint's
`1.000001*r` is unnecessary. Direct conditioning also gives

\[
 V_1^*W=-\frac q{p-1}I+\frac\mu{p-1}P,\qquad
 V_2^*W=-\frac q{p-1}I-\frac\mu{p-1}P.
\]

Since `V=(V1,V2)` has Gram at least `(1-B)I`,

\[
 \|\Pi_{H_1+H_2}W\|\le qr J_{\rm exact},\quad
 J_{\rm exact}=\sqrt{\frac2{1-B}}
   \left[\frac r{1-q}+\frac{2q}{(1-q)(1-4q)}\right].
\]

The projection loss is now `O(q^2)`, rather than the checkpoint's
density-perturbation bound `O(qr)`. The positive local-law majorants are
otherwise unchanged. `raw_prices.prime_bounds(X)` inserts this smaller
projection term and retains the exact arm bound one.

## Sharper correlation with the pure pair

For a mean-zero singleton `f`, condition on `(X1,X2)=(y,z)` and put
`s=chi(z-y)`. Expanding the two predecessor indicators gives the exact
identity

\[
 \mathbb E_m[f(X_0)\mid y,z]=
 \frac{-p(p-5-s)Pf(z)+pPf(y)+pWf(y,z)
       -(p-5)f(z)-(p-6)(1+s)f(y)}
      {(p-3)(p-4-2s)}.
\]

For example the common-predecessor sum used here is

\[
 4\sum_{a\to y,\ a\to z}f(a)
 =-p[Pf(y)+Pf(z)+Wf(y,z)]-(1-s)f(z)-(1+s)f(y).
\]

Multiply the numerator by `(p-4+2s)` to rationalize its denominator.
Projecting to `K12` removes every term depending on only `y` or only `z`.
The remaining scalar `f` coefficients have total at most

    1/(p-3)+2/((p-3)(p-6)),

and the `P f` and `W f` coefficients, whose operators have norm at most
`r`, have total `2p/((p-6)(p-2))`. Hence the prime pure-pair correlation
is bounded by the positive expression

\[
 C=\frac q{1-3q}+\frac{2q^2}{(1-3q)(1-6q)}
       +\frac{2qr}{(1-6q)(1-2q)}.
\]

This prime estimate removes **both** singleton spaces. It must not simply
be tensorized as a one-singleton residual. To obtain the block statement,
split by exact nonconstant-prime support. On singleton supports the prime
bound applies. On supports of cardinality `k>=2`, use the checkpoint's
away-from-`X2` bound `E` and opposite-pair norm `O`: tensor telescoping
gives `k E O^(k-1)<=2EO`. The positive endpoint gate `2(E/q)O<1`, already
valid at `Q=2^24`, gives `2EO<q<=C`. The output supports are orthogonal,
and the whole pure-pair projection preserves them. Thus the same `C`
controls the whole-block `H0`--`K12` correlation. Reversal gives `H2`--`K01`.

## Exact conditional law and the K12--K01 correlation

Condition on `X1=0`, and use the uniform measure on the `p-1` remaining
labels. Put `U=diag(chi(a))` and let `P_sub` be the compressed Paley operator
on this set, with norm at most `sqrt(p)/(p-1)`. The joint density is

\[
 K(a,c)=\frac{p-1}{(p-3)(p-4)}
 [1-\mathbf1_{a=c}+\chi(c-a)] [p-5+\chi(a)-\chi(c)].
\]

Its marginal densities are `1+mu chi(a)` and `1-mu chi(c)`. On uniformly
centered functions its covariance is a combination of the compressed
Paley operator, the scalar diagonal, the commutator `[U,P_sub]`, and the
rank-one term `mu^2 chi tensor chi`. Since `||[U,P_sub]||<=2||P_sub||`,
the conditional maximal correlation is at most

\[
 \frac{\sqrt p/(p-4)+(p-5)/((p-3)(p-4))+4/(p-4)^2}{1-2/(p-4)}
 \le D:=\frac{r+q+4q^2/(1-4q)}{1-6q}.
\]

Conditioning on the whole block `X1`, the endpoint law is a product of
these conditional laws. Both `K12` and `K01` have zero conditional mean
given whole `X1`, so maximal-correlation tensorization and conditional
Cauchy--Schwarz prove their correlation is at most `D`.

## Frames and pure-pair leakage

The five-feature graph still has only the edges

    H0--H1: B, H1--H2: B, H0--H2: A,
    H0--K12: C, H2--K01: C, K12--K01: D.

The original row-sum bound is valid with these new constants. The exact
positive graph majorant is a little stronger. Its Perron eigenvalue is the
largest eigenvalue of the symmetric three-by-three matrix

\[
 \begin{pmatrix}A&C&\sqrt2B\\C&D&0\\\sqrt2B&0&0\end{pmatrix}.
\]

The checker avoids numerical eigenvalues: an upper bound `lambda>D` is
certified by `lambda-A-C^2/(lambda-D)-2B^2/lambda>=0`. Set
`Gamma_F=1+lambda`. The pure-pair substitute uses only `rho_pair=B` and
`eta_pair=2B/(1-B^2)`.

For the three E singleton features, on a prime support `S` the off-diagonal
Gram coefficient is `c_S=(-1)^|S| product_(p in S)1/(p-1)`. Its eigenvalues
are `1-c_S` (twice) and `1+2c_S`. Odd supports cost at most `1+1/(b-1)`;
even supports cost at most `1+2/(b-1)^2`, which is smaller. Thus
`Gamma_E=1+1/(b-1)` is valid for a whole block, improving the earlier
`1+2/(b-1)`.

All final majorants increase in `q,r`. `actual_features.py` checks endpoints
from `2^24` through `2^26` and independently enumerates the actual marginal
and conditional identities at four small primes. The finite checks support
the algebra above; they are not its uniform-prime proof.
