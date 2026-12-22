# Finite layer prices for the square of the average A score

Use the same fixed uniform induced layer chart and positive old root
as in L21_PAIR_SQUARE_TILT.md. Put
\[
 \bar H=(H_0+H_1+H_2)/3,\qquad
 w_u=(1+u\bar H)^2,\qquad 0\le u,\quad u^2\le3.
\]
The new probability law is \(w_u\,d\Gamma_0/\mathbb E_{\Gamma_0}w_u\).
The three scores are permuted by the physical symmetries, so this law
has the same symmetries and accepting support. For positive rational
\(u\), its weight is strictly positive: \(\bar H\) is an integer
divided by \(3\sqrt p\). No changed-marginal congruence is used.

The following formulas are uniform for primes at least the endpoint
\(p_0\ge2^{32}\), subject to their explicit positive gates. Write
\(q=p_0^{-1}\), \(r=\sqrt q\), and retain the positive monotone
quantities \(d_\mu,h_-,b,n,M_\Phi,Z_-,u_H\) from the individual-square
proof. The mixed coefficient \(C_{\rm mix}\) is formula (6) of
MIXED_PAIR_SQUARES.md. Thus the mass-one old physical root satisfies
\(\|T_0\odot H_jH_k\|\le C_{\rm mix}q\) for \(j\ne k\).

Put
\[
\begin{gathered}
 \gamma=u^2/3,\quad \beta=2u^2/3,\quad B=2+r,\quad
 d_u=1+2ur+\gamma,\quad F_u=1+2uB+\gamma B^2,\\
 C_{{\rm nn},u}=3969\cdot16F_u,\\
 C_{{\rm sc},u}=127[4(1+4ur+4\gamma q)+2(q+2ur+\gamma)],\\
 C_{{\rm cr},u}=[256M_\Phi+64d_\mu^2(1+q)^5]F_u,\quad
 C_u=C_{{\rm nn},u}+C_{{\rm sc},u}+C_{{\rm cr},u},\\
 C_{{\rm in},u}=127[9F_u+2(q+2ur+\gamma)].
\end{gathered}                                                     \tag{1}
\]
The replacement \(D^2\le16\) makes the endpoint direction explicit.
Define
\[
 z_-=1+\gamma-\gamma[4q+36qB^2+2q/(1-q)]
                  -2u u_H-\beta C_{\rm mix}q.                    \tag{2}
\]
This bounds the new tilt mass below. Indeed, expand
\[
 w_u=1+2u\bar H+\gamma\,\frac13\sum_jH_j^2
                     +\frac{2u^2}{9}\sum_{j<k}H_jH_k .
\]
The known global first moment is at most \(u_H\), the diagonal
second moment is at least \(1-4q-36qB^2-2q/(1-q)\), and the three
mixed moments have absolute value at most \(C_{\rm mix}q\).

Set
\[
\begin{aligned}
 g_u&=\frac{(2n d_u+C_uq)/(h_-Z_-)
                         +\beta C_{\rm mix}q}{r z_-},\\
 c_u&=\frac{[2ur+\gamma(4/(1-q)+2q)q+
                 (2n d_u+C_uq)/h_-]/Z_-+\beta C_{\rm mix}q}{z_-},\\
 A_u&=\frac{[C_u+C_{{\rm in},u}+910\gamma+
                 2(1+\gamma)b/h_-]/(h_-Z_-)+\beta C_{\rm mix}}{z_-},\\
 \delta_u&=qA_u,\qquad B_u=\frac{qA_u^2}{1-c_u}.
\end{aligned}                                                     \tag{3}
\]
If \(z_->0\) and \(c_u<1\), the mass-normalized new operator obeys
\[
 -g_urI\le T_u\le(1+B_uq)I,\qquad
 \|Q_\nu T_u1\|_2\le\delta_u,\qquad
 \|Q_\nu T_uQ_\nu\|\le c_u.                                      \tag{4}
\]

To prove the negative bound, first omit the mixed products. The base
\(J\otimes J\) times the remaining polynomial is positive
semidefinite: its three coefficients are positive and every score,
and every individual score square, is a positive Gram kernel.
Each one-component term costs at most
\[
 n[1+2ur+\gamma(1-q)]\le nd_u.
\]
The \(63^2\) two-component monomials retain their selected score and
cost \(C_{{\rm nn},u}q\). The single selected coincidences have score
at most \(2r\); equal unordered pair sets have score at most \(1/r\)
and probability at most \(2q^2\). Their absolute polynomial prices
give \(C_{{\rm sc},u}q\). The remaining positive collisions have
polynomial absolute value at most \(F_u\), giving
\(C_{{\rm cr},u}q\). Half compression and old normalization give the
first numerator of \(g_u\). The full mixed-operator estimate adds
\(\beta C_{\rm mix}q\), and the new normalization divides by \(z_-\).

For the centered norm, the unmixed base contributes at most
\(2ur+\gamma(4/(1-q)+2q)q\); these are exactly the separate linear
and square base estimates in the individual-square proof. The
remaining norm prices are unchanged. This proves the formula for
\(c_u\).

For the marginal, the unconditioned base row is constant. In either
one-component term, the linear-score row vanishes exactly after
integrating the passive coordinate. The square row differs from the
constant-score row by at most \(455q\), from the seven-\(q\) bracket
bound and \(|N|\le65\). Both components therefore contribute at most
\[
 2(1+\gamma)bq/\sqrt h+910\gamma q.
\]
The nine input-half collision events and their pair spikes cost
\(C_{{\rm in},u}q\). All remaining unmixed errors cost \(C_uq\).
Coarsen \(h^{-1/2}\le h_-^{-1}\), apply half compression and the old
normalizer once, and add the mixed full-norm error. This proves
\(\delta_u\). The exact mass-one constant block and scalar Schur
comparison give the positive upper bound in (4).

After cancellation of the explicit factor \(r\) in \(g_u\), every
numerator in (1)--(3) is positive increasing in \(q,r\), and every
lower denominator is positive decreasing. The positive price is
explicitly \(qA_u^2/(1-c_u)\). Thus the endpoint bounds are uniform
for every larger prime with the same fixed parameter. Their limiting
negative coefficient is \(\sqrt3+\sqrt7\).

The API is check_l21_square_average.py: prices(p, parameter=Fraction(5,4)).
It exports the same negative_coefficient and positive_B fields as
the individual-square provider, and includes the new mass and L2
marginal bounds. A pointwise marginal range is a separate interface:
use the same physical parameter in the chamber Jensen formula
\[
 R_u\le R_0\frac{(1+u(2+r))^2}{(1-u c_{\rm chamber})^2}.
\]
No pointwise range is inferred from the layer L2 estimate. Native
reference completion and the global scalar remain separate checks.
