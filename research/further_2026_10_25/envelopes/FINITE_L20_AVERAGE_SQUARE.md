# A finite chamber-cut ledger for the average-square pair tilt

The explicit inequalities below have passed independent analytical review. They
concern the L20 chamber cut and its fixed uniform induced half. They do
not supply the L21 layer cut, a native completion, or a selected exponent.
The positive law is

    dGamma_t = [average_(j=0,1,2)(1+t H_j)^2]/Z_t dGamma_0,
    t>=0 rational.

Here H0,H1,H2 are the opposite-base-pair traces divided by r. At a
chamber cut they pair a with c', b with b', and c with a', respectively.
Transposition interchanges H0,H2 and fixes H1. The chamber and layer
symmetries permute these three scores. For positive rational t the weight
is strictly positive, since each H_j is an integer divided by sqrt(p).
On the twelve-distinct-label support, |H_j|<=2+r.

All spaces use probability measure, q=1/p, r=sqrt(q), p=3 modulo4.
The executable exposes all constants, with rational interval arithmetic,
at endpoints p>=2^30. Every denominator is required to be positive.

## Existing exact rectangle and scalar inputs

Let U be the uniform directed injective K22 core C=(a0,a1,c0,c1), and
V the uniform distinct pair b. On their independent product put

    K_C(s)=16·1[s cyclically extends C], kappa_C=E_s K_C(s),
    A(C;b)=K_C(b0)K_C(b1),
    a=A1=(kappa^2-16q kappa)/(1-q),
    A=a tensor1+Cstar+E,
    Cstar=r(sqrt30 z v*+2w e*), ||E||<=N.

The exact definitions and rectangle identity are proved in the frozen
`L20_RANK4_GRAM.md` and `L20_RECTANGULAR_FACTORIZATION.md`. In particular
A*1 is the constant E a, E1=E*1=0, ||z||<=sqrt(gz), and the other three
arms have norm at most1. The existing four-feature bound supplies
||Cstar||<=k r. The histogram supplying N is unchanged and re-evaluated.

Put theta=(1-q)(1-3q)(1-7q), eta=11r+2q and

    a_plus=(1+eta)^2/(1-q),
    a_minus=(1-eta)(1-eta-16q).

These bound a pointwise. Let a2 be the existing upper bound on ||a||2.
The authenticated modular weighted-moment theorem gives

    dk=sqrt((5q+34qr+11q^3)/theta)+2q >=||kappa-1||2.

Unlike the older root-half formula, no deletion of the private labels
occurs in kappa, so its deterministic term is2q rather than30q. Therefore

    da=[(2+eta+16q)dk+15q]/(1-q) >=||a-1||2,
    delta=da/sqrt(1-q).

For any normalized mean-zero actual character-star U_S and invariant
multiplier f, the weighted actual-star identity gives
||f U_S||<=||f||2/sqrt(1-q). Consequently
||a U_S-U_S||<=delta and ||a U_S||<=1+delta.
For the independent private features the corresponding bound is at most
da, so delta remains safe. This is a weighted norm bound, not a
pointwise estimate for a.

The old physical root is the cross-injective restriction in the actual
half mu. Write D for the proved balanced collision norm, eps for its
old scalar-normalizer error, and chi0 for its old marginal variance.
These are exactly the quantities from `l20_collision_balanced.certify`.
The actual-half event in U times V has probability

    h_actual=(1-4q)(1-5q)/(1-q),
    h=(1-4q)(1-5q)<=h_actual.

If J is its isometric embedding, a kernel compression is
h_actual^(-1)J*TJ. An unchanged feature kernel transforms as
J*F=sqrt(h_actual)F_mu, so the
leading feature coefficients themselves acquire no factor h^(-1).
Only norm-bounded remainders pay this factor.

## Explicit pair-product maps

Let A0 be either same-side core pair, and put U_S=W_S/r on mean-zero
auxiliary inputs. In H tensor H, separate the normalized constant
diagonal vector

    e0=(p1[s=t]-1)/sqrt(p-1)

from the mean-zero diagonal and off-diagonal subspaces. For each
S subset core with2<=|S|<=4, the map U_S times U_A0 has a single large
constant output only when S=A0:

    U_A0 times U_A0 = hA·1 e0*+R,
    hA=(1-2q-q^2)/(r sqrt(1-q)).

Here are finite bounds for every other part. Set

    D2=1/(1-q), D3=4/((1-q)(1-3q)), D4=16/theta,
    b1=0, b2=q, b3=2r, b4=2r+q.

These are the exact density bounds for a same-side pair, a three-vertex
fork, and the full core, and the corresponding complete character means.
Let d=|S symmetric_difference A0|, c=|S intersection A0| and
u=|S union A0|. The off-diagonal auxiliary norm is at most

    oS=2sqrt(D2) if S=A0, and sqrt(Du) otherwise.               (1)

For S!=A0 choose one output in S\A0 and one in A0. The selected2-by-2
incidence is two disjoint edges or a three-edge path. Two Paley
transforms give norm q before division by q. Remaining output labels
are fixed as bounded input multipliers, and the density factor is
sqrt(Du). Only S=A0 needs the full K22 counting norm2p, giving2q.
The input s!=t and output distinctness restrictions remain separate
orthogonal compressions; a coupled mask is not discarded.

The mean-zero diagonal part is bounded by

    dS=[1[d!=0]+c r+q+b_|S|]/sqrt(1-2q).                      (2)

Indeed D_H=(Q tensor Q)sqrt(p)1[s=t] has squared Gram1-2q on H.
Its image is r^(-1)[W_(S△A0) minus c character holes
                  -m_A0 W_S-m_S W_A0].
Each hole costs q, m_A0=-q, and every nonempty star has norm at most r.
For S!=A0 the constant-diagonal image additionally costs

    eS=[b_d+cq+b_|S|q]/[r sqrt(1-q)].                         (3)

For S=A0 its exact large constant is removed instead. Orthogonality of
the three input pieces proves the residual bound
RS=sqrt(oS^2+dS^2+eS^2), with eS=0 in the latter case.

For a singleton inside A0 the product with U_A0 costs1/sqrt(1-q).
For a singleton outside it, the three-vertex fork density gives sqrt(D3).
Thus, for the signed and unsigned four-singleton aggregates u,w,

    Rw=1/sqrt(1-q)+sqrt(D3).

Using the exact eleven-star expression z=(sum_S sign_S U_S-2uJ)/sqrt15,
with J unitary, gives

    z times U_A0 = hz·1 e0*+R_z,
    ||R_z||<=Rz=(sum_S RS+2Rw)/sqrt15,
    hz<=hz0/r, hz0=1/sqrt(15(1-q)).                            (4)

Both same-side supports have coefficient+1 in that sum. The private
products satisfy

    ||v times e||<=Rv=sqrt2/sqrt(1-q),
    e times e=he·1 e0*+R_e,
    ||R_e||<=Re=sqrt(4/(1-q)+(2r+2q)^2/(1-2q)),
    he<=he0/r, he0=1/sqrt(1-q).                               (5)

All these bounds retain the shared auxiliary labels. At large p,
Rz tends approximately10.14, Rw to3, Rv tosqrt2, and Re to2.

## The finite linear-score remainder and its marginal

Write L_soft=T[A,A] times average H_j. The centered leading pair
matrix is

    r Lpair = r(Ua Uc*+Uc Ua*+Ub Ub*)/3.

The executable defines a positive remainder E_L by the following
complete six-class expansion. The formulas below use z0=sqrt(gz),
c1=sqrt30, hz=hz0/r, he=he0/r; averaging a core value twice and a
private value once always means(2core+private)/3.

* Rank/rank: r(2delta+delta^2).
* Rank/star, core: 2q(1+delta)(c1 Rz+2Rw).
* Rank/star, private: 2q[c1 z0 a2 Rv+2(a2 Re+he da)].
* Star/star, core:
  r^3[30(Rz^2+2hz Rz+hz^2/(p-1))+4c1(Rz+hz)Rw+4Rw^2].
* Star/star, private:
  r^3[30gz Rv^2+4c1 z0 Rv(Re+he)
      +4(Re^2+2he Re+he^2/(p-1))].
* Nonstar/rank: 2(1+delta)N.
* Nonstar/star, core: 2N[c1(hz0+rRz)+2rRw].
* Nonstar/star, private: 2N[c1 z0 rRv+2(he0+rRe)].
* Nonstar/nonstar: N^2/r.
* The raw pair means add at most qr a2^2.

The star/star double-large term uses the exact contraction
(e0_at* tensor I_b)Swap_ab(e0_at tensor I_b)=I_b/(p-1).
Single-large terms use ordinary norm inequalities. For the nonstar/star
core term, apply the input product map X times U_c, then E fiberwise,
then the output row U_a (norm at most1/r), and finally the free private
arm. The scalar prefactor q gives N(h0+rR). The private case interchanges
the two spaces. This proves the displayed improvement over the generic
2kN triangle bound without creating an independent auxiliary copy.

The rank/star large constants are retained, not silently dropped from
the marginal. At a core score, their contraction on the other side is
the vector obtained by applying aU_c tensor v to e0; its norm is at most
1+delta and its mean is zero by translation invariance and independence.
The private score similarly uses w tensor e, with scalar E a<=a2.
Only the input-constant placement contributes to QL_soft1. Consequently

    ell0=[2c1 hz0(1+delta)+2he0 a2]/3,
    ||Q L_soft1||<=ell0 r+E_L,
    ||Q L_soft||<=r(1+2ell0)+E_L.                              (6)

The leading ell0 tends(2sqrt2+2)/3=1.6094757... . For the private score,
the output a times a large constant is split into its mean and Qa;
the latter is exactly the he da term already charged above. Thus(6)
does not follow merely from a twice-centered operator estimate.

After actual-half compression, J1=sqrt(h_actual)1+v with
||v||=sqrt(1-h_actual).
Since Q_mu J*1=0, the compressed row norm is bounded by

    (ell0 r+E_L)/sqrt(h)
       +[r(1+2ell0)+E_L] sqrt(8q/(1-q))/h.                    (7)

The inequalities1-h_actual<=8q/(1-q) and h_actual>=h were used to
keep a positive monotone formula.

## Whole-rectangle square estimate and physical collisions

The exact auxiliary splitting proved in
`FINITE_PAIR_SQUARE_REMAINDER.md` applies to A itself. Its row square
is256a(C), and its column square is the constant256E a. Therefore

    ||T[A,A] times H_j^2-(1-2q)^2 T[A,A]||
       <=256 c0 a_plus q, c0=4/(1-q)+2q.

As ||T[A,A]||=||A||^2<=a2^2, the full soft square error is

    E_Bsoft=4q a2^2+256c0 a_plus q.                           (8)

This is a full operator estimate, including the constant sector. It
replaces the old six-class square argument; those prices are not added.

Equal opposite pair sets are the only large collision scores. Their
independent soft row masses are bounded by

    P_private=512(Ea)_up q^2/(1-q),
    P_core=32a_plus(1+eta)^2 q^2/theta,
    P=(2P_core+P_private)/3.                                 (9)

For the private case the unordered pair pin has probability2/[p(p-1)]
and A<=256. For a core case, conditioning the fixed pair leaves two
ordered predecessors among(p-3)/4 points. The extra cyclic conditions
leave at most p(1+eta)/16 points, so the conditional A average is at
most16(1+eta)^2/[(1-3q)(1-7q)]. Integrating the other private pair gives
a(C). These facts prove(9), including the unordered factor2.

Away from equal pair sets, repeated-root reduction gives |H_j|<=2+r.
The balanced collision norm D is a pointwise row/column bound. Thus

    E_Lcollision=(2+r)D+P/(h r),
    E_Lraw=E_L/h+E_Lcollision,
    E_Braw=E_Bsoft/h+[(2+r)^2-1]D+P/(h q).                    (10)

The extra positive terms in(9) can overlap other collision strata;
this is a harmless upper bound, not an assumption of independence.
The normalized square input is e=E_Braw/(1-eps), and the normalized
linear row input ell is(7)+E_Lcollision, divided by1-eps.

## Normalizer and pointwise Jensen premise

Before global injectivity the root is the product of two cyclic K222
components. Each score pairs one whole base pair from each component;
both pair marginals are exactly uniform distinct. Hence E H_j=q^(3/2).
At most36 cross-component coordinate coincidences have probability q.
The equal-pair event has probability2/[p(p-1)]. It follows that

    |E_Gamma0 Hbar|<=hmean
      =[72q+37qr+2qr/(1-q)]/(1-36q).                         (11)

For the pointwise conditional first moment, use the pinned strict-core
denominator from the separately proved balanced first-marginal lemma:

    Dcore=(1-q)^4-16r-144q-512qr-512q^2.

Two tested same-side vertices have numerator

    Nsame=148q+616qr+580q^2.

To check this independently, the16 internal graphs contribute
m^2+16rm+80q+32qm+256qr with m=2r+2q. The two same-side collision
strata cost32q+256qr+512q^2. The80q is32 from disjoint matchings,
32 from stars centered on the untested side, and16 from the cycle;
the other two stars retain the other tested mean and give32qm.
Thus a core score has soft conditional bound

    c_core=(Nsame/Dcore+2q)/r.

The exact without-replacement cyclic-pair formula gives

    gamma=(24r+8q)/(1-eta), d=16q/(1-eta-16q),
    c_private=[4q+(1+d)gamma^2+d]/r,
    c_soft=(2c_core+c_private)/3.

Input core/private coincidences occur before the actual-half compression.
The soft conditional private pair is uniform in a cyclic set of size
at least p(1-eta)/16. The eight such equalities therefore cost

    Iinternal=128q a_plus(Ea)_up/(1-eta).

Multiply the exact conditional ratio by h_actual and use
h_actual D<=D in both conservative directions. Writing
Rlow=a_minus^2-Iinternal-D, a valid physical conditional bound,
required positive by the checker, is

    c_cond=[a_plus(Ea)_up c_soft
              +(2+r)(Iinternal+D)+P/r]/Rlow.                 (12)

It tends approximately299r. This is used only for Jensen and the
pointwise range; the much smaller L2 bound(6)--(7) prices variance.

## Fixed-reference negative and positive caps

The old raw centered leading matrix is the exact eighteen-feature M18.
Retain the positive a tensor a rank. A valid raw remainder is

    E0soft=2r da(sqrt30 sqrt(gz)+2)+k^2q
                  +2a2 N+2krN+N^2,
    E0raw=E0soft/h+D.

For an absolute centered norm add da^2/h for the positive Qa rank.
The actual eighteen-feature synthesis has the existing certified upper
Gram bound Gamma. For lambda=2t/(1+t^2), the negative coefficient of
M18+lambda Mpair is the unique g>sqrt26 satisfying

    3g^3+lambda g^2-90g-26lambda=0.

The other negative blocks are at most2 and lambda/3. Its full norm is
at most sqrt30+lambda/3. This is the exact previously proved pair-tilt
matrix, now synthesized with the finite actual Gram bound.

Put z=1+t^2-2t hmean-t^2 e and zraw=(1-eps)z. Then

    Etotal=(1+t^2)E0raw+2t E_Lraw+t^2 E_Braw,
    g_center=[(1+t^2)g r Gamma+Etotal]/zraw,
    c_center=[(1+t^2)(sqrt30+lambda/3)r Gamma
                 +Etotal+(1+t^2)da^2/h]/zraw.

The exact mean-zero marginal bound is

    dnew=[(1+t^2)sqrt(chi0)+2t ell+t^2 e]/z.

Whenever z>0, tc_cond<1 and c_center<1, the constant-block Schur
comparison proves the full-space fixed-mu bounds

    T_t>=-[g_center+dnew^2/(1+g_center)]I,
    T_t<= [1+Bq]I,
    B=dnew^2/[q(1-c_center)].                                (13)

Its marginal variance is at most dnew^2, and its marginal range ratio
is at most the old ratio times(1+t(2+r))^2/(1-tc_cond)^2. These are
exactly the finite inputs of `global/TILTED_ROOT_RESTORATION.md`.

All proofs here keep the original uniform induced half as reference.
No actual-new-marginal congruence is used to improve(13), and no old
restoration data are silently reused. A new native construction must
also verify the layer cut and all thirteen reference inequalities.

## Uniform use above a prime endpoint

The small coarsenings in a_minus, h, (8) and (12) are intentional.
After dividing each remainder by its displayed power of r or q,
every numerator is a sum of nonnegative increasing functions of q,r,
and every positive denominator decreases as q,r increase. The existing
N/q, actual-frame and old-normalizer/variance inputs have the same
proved property. Hence g_center/r, c_center/r and dnew/r increase
toward a smaller prime endpoint. Write these three coefficients as
G,C,D. The final negative coefficient is

    G+D^2 r/(1+Gr).

It is increasing jointly in G,D,r whenever Dr<1: its derivative in G
is1-D^2r^2/(1+Gr)^2>0, and the other two derivatives are nonnegative.
The checker explicitly gates dnew=Dr<1. Likewise
B=D^2/(1-Cr), variance/q=D^2, and the range multiplier are increasing
on the gated domain. Thus a row computed at X supplies uniform bounds
for every relevant prime p>=X; the endpoint tests are not used as a
substitute for this monotonicity argument. The parameter t is held
fixed within each prime band.

## Independent review and reproduction

The local-law reviewer independently checked the six linear classes, the
private large-diagonal charge, the entangled contraction, the one-sided
row coefficient, the actual-half compression, the whole-rectangle square
identity, both collision-spike masses, the conditional sixteen-graph
ledger, and the uniform endpoint argument. This review passed with the
retained authenticated N, D, and old variance inputs as explicit premises.
The global reviewer separately checked the normalization, both Schur
comparisons, the square product factorization, and the collision and
marginal interfaces. The upper-range reviewer independently checked the
actual-half, normalizer, and fixed-reference Schur interfaces.

`finite_l20_average_square.py` is the producer. The separate
`check_finite_l20_average_square.py` reconstructs all normalized
coefficients using six support types, without importing the producer,
and compares twenty interval quantities for each endpoint and parameter.
The adjacent grid and review JSON files record the exact command inputs
and source hashes. These checks certify this chamber ledger; the layer
cut, native reference inequalities, and global scalar closing remain
separate required verifications.
