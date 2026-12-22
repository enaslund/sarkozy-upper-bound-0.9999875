# Restoration for both positive pair-score families

The finite marginal-transfer lemma in `paper.tex` allows an arbitrary
nonnegative quadratic baseline kappa. This includes the average of
individual squares (kappa=1) and the square of the average (kappa=1/3).

Let K have mass one in the fixed half chart, marginal variance at most
delta0² and marginal range ratio R. Put Hbar=(H0+H1+H2)/3, L=K Hbar,
and B=K V, where V is either the average of Hj² or Hbar². Suppose

```
||B-kappa K|| <= e,  ||Q L1|| <= ell,
|<1,L1>| <= h,  |E_old(Hbar|x)| <= c,  |Hj| <= b.
```

For the normalized positive tilt K(1+2u Hbar+u² V)/Z, set

```
s=1+kappa u²,  z=s-2u h-u² e>0,  uc<1.
d=(s delta0+2u ell+u² e)/z.
```

Its marginal variance is at most d². Indeed, the centered marginal
numerator is s QK1+2u QL1+u²Q(B-kappa K)1. The projection is a
contraction; the last term costs e, with no additional centering factor.
The mass is at least z by the same decomposition.

Both choices satisfy V>=Hbar² pointwise. Conditional Jensen therefore
bounds the row multiplier below by (1-uc)², and its upper bound is
(1+ub)². The marginal range ratio is at most
R(1+ub)²/(1-uc)². The common scalar normalizer cancels from this ratio.

For independent prime factors, use M=product R_i and
chi=product(1+d_i²)-1. These are the inputs consumed by both separate
global scalar assemblies. The family and parameter are authenticated
per band; no moment of one family is assigned to another.

The same constant-block Schur argument in `TILTED_ROOT_RESTORATION.md`
gives full negative bound -g-d²/(1+g) from a centered negative bound
-g, and positive bound 1+d²/(1-c0) from centered norm c0<1. The
two physical cuts still require their own proved spectral inputs and
the complete reference recompletion.
