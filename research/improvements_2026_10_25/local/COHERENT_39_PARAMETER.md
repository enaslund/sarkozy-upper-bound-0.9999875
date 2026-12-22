# A parameter interval for the finite coherent39 law

This note changes only the scalar parameter of the reviewed39-trace
physical score. It does not change its dictionary, symmetries, accepting
support, reference charts or coefficient accounting. The positive floor
is fixed at eta=1/100, and

    0 <= t <= t*=12/5,  sigma=13/75,
    z(t)=1+eta+sigma t²,  lambda(t)=2t/z(t),
    lambda*=12000/5021,  alpha=lambda(t)/lambda*.

The law is Gamma0[eta+(1+tH)²], normalized by its actual mass.
The exact identity

    t* z(t) - t z(t*) =
       (t*-t)(1+eta-sigma t t*)

and 1+eta-sigma(t*)²=29/2500 prove 0<=alpha<=1.
Hence at either cut

    M_old+lambda(t)C =
       (1-alpha)M_old+alpha(M_old+lambda*C).

The already proved matrix orders therefore give the chamber coefficient

    g_ch(t)=(1-alpha)sqrt30+alpha(5413/1000).

The layer coefficient stays219/100: the old layer matrix has negative
coefficient kappa=(sqrt3+sqrt7)/2<219/100 and the endpoint matrix has the
same219/100 certified cap. Its invariant coefficient is at most
lambda(t)*21/100<1. The chamber invariant order likewise interpolates
from zero; it remains below the displayed chamber cap. The centered
upper leading norm remains4z(t)Gamma r on the layer domain.

## Finite layer specialization

Use every definition and estimate of FINITE_COHERENT_39_LAYER.md,
replacing its fixed t by the parameter t and z by z(t). Explicitly,

    h=1-9q, d=8/(1-q²), M=d(1+q)³, Gamma=1+1000r,
    BH=14+r, W(t)=eta+(1+t BH)²,
    Csoft(t)=[1100z(t)+2t(13/5)100000+t²200000+10]/h,
    Ccross(t)=W(t)[384M+72d²(1+q)^5]/h,
    Cexc(t)=9830400d²[(1+eta)q²+2t(13/5)qr+
                                  t²(13/5)²q]/h,
    C(t)=Csoft(t)+Ccross(t)+Cexc(t).

The linear estimate is multiplied by2t, the full covariance by t²,
and the old root remainder by z(t). These estimates were proved
separately and have no parameter-dependent premise. The10q mean
centering allowance remains valid since it was bounded at t* and
is nonnegative and linear in t. The regular and exceptional collision
weights are exactly their displayed positive quadratic polynomials.

After centering in the fixed uniform six-distinct half,

    Traw=z(t)J+Lcen+R, Lcen1=0, ||R||<=C(t)q,
    Lcen >= -z(t)(219/100)Gamma r I,
    ||Lcen|| <=4z(t)Gamma r.

Thus m=z-Cq, delta=Cq/m, c=(4z Gamma r+Cq)/m and

    g21=[z(219/100)Gamma+Cr]/m + C²qr/m²,
    B21=C²q/[m²(1-c)]

give the same full lower/positive orders, normalized variance delta²
and range multiplier W(t)/eta on the gates m>0,c<1.
For each fixed t these are uniform endpoint majorants for p>=X,
by exactly the positive-coefficient proof of the fixed provider.
No monotonicity in t of the resulting price is claimed.

The separate API is finite_coherent_39_general_layer.py, prices(p,t)
or bound(p,t). The frozen fixed-t provider is unchanged. The
independent checker reconstructs every rational scalar, proves the
convexity gates and checks exact equality with the fixed provider's
authenticated report at t=t*. Chamber prices use the same parameter
and must be separately authenticated before native completion.
