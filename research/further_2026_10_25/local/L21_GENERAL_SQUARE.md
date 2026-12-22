# General parameter in the individual-square layer law

This is a separate parameter extension of L21_PAIR_SQUARE_TILT.md.
The original proof, producer, and endpoint table remain unchanged.
All spaces and norms have probability normalization. The half chart
is the fixed uniform induced layer half, not a new marginal chart.

Let \(p\equiv3\pmod4\), \(q=1/p\), \(r=\sqrt q\), and choose a fixed
rational \(t\ge0\). The positive accepting law is the old root
reweighted by
\[
 w_t=\frac13\sum_{j=0}^2(1+tH_j)^2
     =1+2t\bar H+t^2\frac13\sum_jH_j^2 .
\]
Physical symmetries permute the three scores. For rational \(t>0\)
each square is strictly positive, since \(H_j\) is an integer
divided by \(\sqrt p\). At \(t=0\) the law is the old root.

Retain the individual-square proof's quantities
\[
\begin{gathered}
 d_\mu=8/(1-q^2),\quad h_-=1-9q,\quad
 b=6+51d_\mu,\quad \kappa=(\sqrt3+\sqrt7)/2,\\
 n=\kappa(1+5r)r+bq,\quad M_\Phi=d_\mu(1+q)^3,\\
 Z_-=(1-bq)^2-
 q[18M_\Phi^2+384M_\Phi+72d_\mu^2(1+q)^5],\\
 u_H=\frac{q[72+37r+2r/(1-q)]}{1-36q}.
\end{gathered}
\]
For an endpoint \(p_0\ge2^{32}\), put
\[
\begin{gathered}
 \gamma=t^2,\quad B=2+r,\quad d_t=1+2tr+\gamma,\quad
 F_t=1+2tB+\gamma B^2,\\
 C_{{\rm nn},t}=3969\cdot16F_t,\\
 C_{{\rm sc},t}=127[4(1+4tr+4\gamma q)+2(q+2tr+\gamma)],\\
 C_{{\rm cr},t}=[256M_\Phi+64d_\mu^2(1+q)^5]F_t,\quad
 C_t=C_{{\rm nn},t}+C_{{\rm sc},t}+C_{{\rm cr},t},\\
 C_{{\rm in},t}=127[9F_t+2(q+2tr+\gamma)],\\
 z_t=1+\gamma-\gamma[4q+36qB^2+2q/(1-q)]-2t u_H .
\end{gathered}                                                     \tag{1}
\]
Define the full lower price, centered norm, and row coefficient by
\[
\begin{aligned}
 g_t&=\frac{2nd_t+C_tq}{h_-Z_-z_t r},\\
 c_t&=\frac{2tr+\gamma(4/(1-q)+2q)q+
                    (2nd_t+C_tq)/h_-}{Z_-z_t},\\
 A_t&=\frac{C_t+C_{{\rm in},t}+910\gamma+
                    2(1+\gamma)b/h_-}{h_-Z_-z_t},\\
 \delta_t&=qA_t,\qquad B_t=\frac{qA_t^2}{1-c_t}.
\end{aligned}                                                     \tag{2}
\]
On the positive gates \(h_->0\), \(bq<1\), \(Z_->0\), \(z_t>0\),
and \(c_t<1\), the normalized new operator satisfies
\[
 -g_t rI\le T_t\le(1+B_tq)I,\qquad
 \|Q_\nu T_t1\|_2\le\delta_t,\quad
 \|Q_\nu T_tQ_\nu\|\le c_t.                                      \tag{3}
\]

## Proof and exact specialization

The individual-square proof separates the constant, linear, and
quadratic score terms, so their coefficients are now \(1,2t,t^2\).
The base \(J\otimes J\) term is positive semidefinite. Each
one-component term costs
\(n[1+2tr+t^2(1-q)]\le nd_t\). The two-component masks keep the
same two-Paley factorization and the bound \(|H_j|\le B\), giving
\(C_{{\rm nn},t}\). The one-active-vertex conditional density is
bounded by \(4\), independently of the parameter.

At a single selected coincidence \(|H_j|\le2r\), and the union mass
is at most \(4q\). At an equal unordered pair \(|H_j|\le1/r\),
and its mass is at most \(2q^2\). The polynomial absolute bounds
are respectively \(1+4tr+4t^2q\) and \(1+2t/r+t^2/q\).
These give \(C_{{\rm sc},t}q\). The remaining positive collisions
use \(F_t\), giving \(C_{{\rm cr},t}q\). Apply the same half
compression and old scalar normalization once.

The old global first score moment is bounded by \(u_H\). Its
diagonal second moment is at least
\(1-4q-36qB^2-2q/(1-q)\), so the tilt mass is at least \(z_t\).
This proves the lower order in (3). The separate centered base
prices are \(2tr\) and \(t^2(4/(1-q)+2q)q\), giving \(c_t\).

For the marginal, the unconditioned base row is constant, and the
one-component linear row vanishes exactly after passive-coordinate
integration. Each quadratic row differs from its constant-score
row by at most \(455q\), giving \(910t^2q\) for both placements.
The constant-score and quadratic constant pieces together have
price \(2(1+t^2)bq/\sqrt h\). Input-half collisions have precisely
the absolute polynomial price \(C_{{\rm in},t}q\); all remaining
errors cost \(C_tq\). Use \(h^{-1/2}\le h_-^{-1}\), divide by the
old and new scalar normalizers, and apply the mass-one constant
block Schur comparison. This gives the row and positive prices
in (2)--(3).

For fixed \(t\), all normalized numerators are positive increasing
in \(q,r\), while all lower denominators are positive decreasing.
Cancel the explicit \(r\) in \(g_t\) before interval evaluation.
The positive coefficient is explicitly \(qA_t^2/(1-c_t)\).
Thus endpoint evaluation is uniform for every larger prime.
The limiting negative coefficient remains \(\sqrt3+\sqrt7\).

At \(t=1\), the formulas reduce to the existing proof:
\(F_t=(3+r)^2\), the selected collision polynomial is
\(127(6+20r+18q)\), the row correction is \(910+4b/h_-\), and the
mass lower bound is unchanged. The companion checker verifies
exact equality of all seven exported price fields at every
default endpoint with the retained \(t=1\) implementation.

The matching chamber proof is
../envelopes/FINITE_L20_AVERAGE_SQUARE.md with the same parameter.
Its Jensen estimate supplies the pointwise marginal range
\[
 R_t\le R_0\frac{(1+t(2+r))^2}{(1-tc_{\rm chamber})^2};
\]
the layer \(L^2\) price does not replace that pointwise premise.
Native recompletion and the complete global scalar are still required
before selecting a changed first-band parameter.
