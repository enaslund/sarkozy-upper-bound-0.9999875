# Finite chamber bounds for the square of the average pair score

This is a separate extension of the frozen finite average-of-squares
ledger. It does not edit that ledger or select a new exponent. The
positive law considered here is

```
Gamma_u = Gamma_old (1+u Hbar)^2/Z,
Hbar=(H0+H1+H2)/3,  u>=0 rational.
```

The notation and all retained linear, collision and marginal inputs are
those of `FINITE_L20_AVERAGE_SQUARE.md`. The three scores are paired
core/private traces in the fixed chamber chart. Their average is
symmetric and chamber/layer invariant. On strict support it has absolute
value at most2+r. For rational positive u the multiplier is strictly
positive, since Hbar is an integer divided by3sqrt(p).

## Two finite mixed soft bounds

All raw pair maps use the full auxiliary label space. The identity
`raw_pair = r U_pair - q·1` and the previously proved product maps give

```
pZ = 1/sqrt(15(1-q)) + r Rz + q sqrt(gz),
pW = r Rw + q,             pV = r Rv + q,
pE = 1/sqrt(1-q) + r Re + q,
Araw = r(1+delta_a) + q a2,
T = sqrt(30) pZ pV + 2 pW pE.
```

For the mixed core/private score H0H1, expand the two exact rectangles
`A=a⊗1+Cstar+E`. The six class prices are

| Class | Price |
|---|---:|
| rank/rank | Araw² |
| rank/star, both placements | 2 Araw T |
| star/star | T² |
| remainder/rank, both placements | 2 N Araw/r |
| remainder/star, both placements | 2 N T/r |
| remainder/remainder | N²/q |

Thus the complete soft mixed norm is at most

```
C01=(Araw+T+N/r)^2.
```

For clarity, in the rank/star class the two maps have norms
`Araw*pY` and `r*pX`; multiplication by the star coefficient r and
division by the two-score normalization q leaves Araw*pX*pY.
For star/star the products are `(pXi*pYi)(pXj*pYj)`, since its r²/q
factor is one. In the remainder/star class, apply E fibrewise on its
own core/private variables while retaining both auxiliary labels;
then apply the raw pair map on the unoccupied side and the old
feature-times-raw-pair map on the other side. This is the same explicit
shared-label composition as in the proved asymptotic mixed lemma and
costs N*pX*pY/r. The q terms above pay every raw pair mean, so no
additional mean correction is omitted. H1H2 is the transposed case.

There is a stronger whole-rectangle estimate for H0H2. Under the full
uniform four-label cube the map
`S_ac(C;s,t)=psi_a(s)psi_c(t)` is a tensor product of two raw pair
maps, each of norm at most r. The actual core density is at most
16/theta, so `||S_ac||<=4q/sqrt(theta)`. The positive product-map
bound and `sup||Arow||²<=256a_plus` give

```
||A·S_ac||² <=4096 a_plus q²/theta.
```

The common auxiliary labels remain in the private swap, as in the
whole-A square proof. Consequently

```
C02=4096 a_plus q/theta
    >= ||T[A,A] H0 H2||.
```

No bound for a general Schur multiplier is asserted. These are explicit
factorizations on the named probability spaces.

## Physical collisions and the complete quadratic remainder

Let Ediag be the previous soft square-minus-old price, and let Pc,Pb
be its core and private equal-pair spike masses. For cross products,

```
|Hi Hj| <= (Hi²+Hj²)/2.
```

Therefore a physical mixed core/core deletion costs at most
`(2+r)^2 D+Pc/(h q)`, and a core/private deletion costs at most
`(2+r)^2 D+(Pc+Pb)/(2h q)`. These use the positive old deleted
kernel and the already proved row-and-column spike bounds; no signed
Schur monotonicity is used. It follows that the full raw remainder from
one third of the old kernel is bounded by

```
Ebar_raw = [Ediag/3+(2/9)(C02+2C01)]/h
            +[(2+r)^2-1/3]D+P/(h q),
P=(2Pc+Pb)/3.
```

Equivalently, this is the old physical diagonal remainder divided by
three, plus2/9 times the three complete mixed prices. On dividing by
the old scalar normalizer, put `ebar=Ebar_raw/(1-eps)`. Then

```
||K Hbar²-K/3|| <= ebar
```

on the same fixed actual-half chart as the old normalized root K.

## Finite spectrum and restoration

The linear inputs ell, mean_h and c_cond are unchanged because the
linear score is still Hbar. Define

```
s=1+u²/3,  lambda=2u/s,
z=s-2u mean_h-u² ebar,
d=[s sqrt(chi_old)+2u ell+u² ebar]/z,
Rtotal=s E0raw+2u ELraw+u² Ebar_raw.
```

Let g be the root above sqrt(26) of
`3g³+lambda g²−90g−26lambda=0`. The same actual eighteen-feature
matrix gives

```
gc=[s g r Gamma+Rtotal]/[(1-eps)z],
cc=[s(sqrt(30)+lambda/3)r Gamma+Rtotal+s da²/h]/[(1-eps)z].
```

When z>0, u*c_cond<1, cc<1 and d<1, the complete fixed-reference
negative coefficient is `[gc+d²/(1+gc)]/r`, the positive coefficient
is `B=d²/[q(1-cc)]`, the single marginal variance is at most d²,
and its range ratio is at most
`Rold(1+u(2+r))²/(1-u*c_cond)²`.

For fixed u all new normalized numerators are positive monotone in
q,r, and every lower denominator is decreasing. The endpoint proof in
the frozen individual-square note therefore applies without change.
The algebraic leading strength is at most sqrt(3), since
`2u/(1+u²/3)<=sqrt(3)`. These are chamber and marginal bounds only.
The other cut must be proved for this same square-of-average law before
native completion or any exponent can use them.

## Independent review and reproduction

The local-law reviewer checked the six mixed classes and the complete
assembly. In particular, the diagonal and cross coefficients give
exactly `((2+r)^2-1/3)D` and the single spike price `P/(h q)`.
The independent upper-law reviewer checked the same collision sum,
the raw versus normalized mass, the coefficient `s=1+u²/3`, the
direct marginal estimate, the positive rank term and endpoint
monotonicity. Both reviews passed. The separate layer proof is
[L21_SQUARE_AVERAGE.md](../local/L21_SQUARE_AVERAGE.md); its prices
must be used at the same value of u.

The producer and independent normalized-coefficient assembly can be
replayed from the repository root:

```sh
python3 research/further_2026_10_25/envelopes/finite_l20_square_average.py \
  --output /tmp/finite_l20_square_average.json
python3 research/further_2026_10_25/envelopes/check_finite_l20_square_average.py \
  /tmp/finite_l20_square_average.json --output /tmp/check_finite_l20_square_average.json
```

Use the project Python environment when the retained primitive
providers require their numerical dependencies. The finite checker
also replays the exact raw-pair Gram at small primes. These arithmetic
checks supplement the uniform product proofs; they are not substitutes
for the layer, native completion, restoration or global closing gates.
