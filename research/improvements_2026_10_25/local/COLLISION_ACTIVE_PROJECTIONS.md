# Exact active-space projections of the root's pin-incidence kernels

This is an exact independent-half lemma for the twenty surviving
single-coincidence channels of the L20 root. It is not yet a finite
bound for the full deleted collision operator: the remaining pinned
cross polynomial, multiple collisions, and physical half conditioning
must still be priced. All operators use probability normalization.

Let p be a prime congruent to3 modulo4, q=1/p, and r=sqrt(q).
The core C=(a0,a1,c0,c1) has the uniform injective directed K22 law
(every ai points to every cj). The private pair b=(b0,b1) is uniform
ordered distinct and independent of C. Put

    sigma=(-1,-1,+1,+1),
    K_C(t)=product_i (1+sigma_i chi(t-C_i)),
    kappa(C)=E_t K_C(t),
    A(C;b)=K_C(b0)K_C(b1),   a(C)=E_b A(C;b),
    a2=||a||2,   abar=E_C a,   akappa=E_C[a kappa].

The exact rectangle has A=a tensor1+C0, where
C0 1=C0*1=C0*a=0. Its protected space is the orthogonal sum

    P0=I_core tensor J_pair,
    P1=P_a tensor Q_pair.

Identify P1 with the mean-zero private space by the isometry
g -> (a/a2) tensor g. Assume a2>0; this holds on the large-prime
domain used by the root construction.

## 1. Coordinate and weighted pin maps

Let H=L2_0(Fp). Write V_i h(C)=h(C_i), B_l h(b)=h(b_l), and

    w=(V0+V1+V2+V3)/2,
    u=(V0+V1-V2-V3)/2,    v=(B0+B1)/sqrt2,
    W h(b)=E_t chi(t-b0)chi(t-b1)h(t),   e=W/r,
    Z h(C)=E_t K_C(t)h(t)/(sqrt15 r).

For avoidance of a Paley sign ambiguity, define
R_l h(b)=E_t chi(b_l-t)h(t). Thus R0+R1 is the negative of
the usual sum with chi(t-b_l). Put T_epsilon=epsilon(R0+R1)+W.
For epsilon in {-1,+1}, let

    f_epsilon(b;t)=product_l(1+epsilon chi(b_l-t)),
    F_i^epsilon h(C,b)=f_epsilon(b;C_i)h(C_i),
    G_l h(C,b)=K_C(b_l)h(b_l).

The following projections are exact on H:

    P0 F_i^epsilon=(1-q)V_i,
    P1 F_i^epsilon=(abar/a2) T_epsilon,
    P0 G_l=sqrt15 r Z,
    P1 G_l=(akappa/a2) B_l.                         (1)

Here and below the P0 output is identified with the core space.
Indeed E_b f_epsilon(b;t)=1-q. Translation invariance gives
E[a|C_i=t]=abar and E_C[a K_C(t)]=akappa, independently of t.
Expanding f_epsilon gives the second formula; its private mean
vanishes for h in H. Uniformity of b_l gives the third formula.
No independence between the four core coordinates is asserted.

## 2. The sixteen core pins

On a core coincidence C_i=D_j=t the incident cross factors left on
the two halves are precisely f_{sigma_j}(b;t) and
f_{sigma_i}(b';t). The auxiliary mean-zero part of its constant
remaining-cross-polynomial kernel is therefore
q F_i^{sigma_j}(F_j^{sigma_i})*. Sum these sixteen terms to form

    K_core,H=q sum_(i,j) F_i^{sigma_j}(F_j^{sigma_i})*.

Set k=abar/a2. Its protected blocks are exactly

    P0 K_core,H P0 = 4q(1-q)^2 w w*,
    P1 K_core,H P1 = 16q^2 k^2 e e*,
    P0 K_core,H P1
      =4q(1-q)k[-2u(R0+R1)*+2wW*].               (2)

For example, the private block uses
sum_i T_{sigma_i}=4W, since sum_i sigma_i=0.
The mixed block in (2) is O(qr), with an explicit norm bound from
the displayed maps. These identities retain the pairing of the two
incident signs; replacing all sixteen terms by their absolute norms
would lose this cancellation.

The equality kernel also has an auxiliary constant-label part.
It must not be omitted. Since P0 F_i^epsilon 1=(1-q)1 and
P1 F_i^epsilon 1=0, that part has protected compression

    16q(1-q)^2 J_core on P0, and zero other blocks. (3)

Ordinary half centering removes (3) exactly.

## 3. The four private pins

On b_l=b'_m=t the incident factors are K_C(t)K_D(t).
The four constant remaining-polynomial kernels have mean-zero part

    K_pair,H=q(G0+G1)(G0+G1)*.

Writing k'=akappa/a2, (1) gives

    P0 K_pair,H P0 = 60q^2 Z Z*,
    P1 K_pair,H P1 = 2q(k')^2 v v*,
    P0 K_pair,H P1 = 2sqrt30 q r k' Z v*.          (4)

This entire four-pin sum is positive semidefinite. Its constant-label
part has protected compression

    4q kappa tensor kappa on P0, zero other blocks. (5)

After ordinary centering (5) becomes
4q(Q kappa) tensor(Q kappa). The usual pointwise cyclic-extension
estimate kappa=1+O(r) makes its norm O(q^2).

## 4. Consequence and remaining obligation

Equations (2)--(5) show that the leading protected compression of
the constant pin-incidence part is

    4q w w* + 2q v v* + O(qr),

apart from the positive constant block in (3), which ordinary
centering removes. On the dominant old v/Z negative channel the
v term has Rayleigh cost asymptotic to q, while the w direction is
in the separated secondary channel. This is a precise reason to
seek a gap allocation of collision costs.

The true pinned root kernel still contains the product of the
remaining cross-edge factors. Subtracting its constant term leaves
a conditional character operator which must be bounded uniformly.
Likewise the full pin kernels have protected/complementary cross
blocks, and overlapping coincidences require separate positive
strata. The present theorem does not identify those operators with
(2)--(5), does not claim that their norms decrease under an
injectivity mask, and does not yet replace the certified96q ledger.

The companion exact checker verifies the conditional affine
identities, private-pair character means, incident-edge geometry,
and the sixteen/four block sums at small primes. The uniform proof
is the probability-normalized calculation above.

Independent analytical review by the envelope worker passed. The
review separately rederived the signed core cross block and both
full auxiliary constant-label terms; it retains the unpriced
remaining-polynomial and complementary-space qualifications.
