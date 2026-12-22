# Finite mixed products of the three opposite-pair scores

This note concerns the three A scores, not the 48 balanced B scores.
It supplements the proved individual-square law without changing its
producer or selected prices. All norms use probability normalization.
Put \(q=p^{-1}\), \(r=\sqrt q\), with \(p\equiv3\pmod4\).

The chamber estimates below use the exact rectangle and finite product
maps of ../envelopes/FINITE_L20_AVERAGE_SQUARE.md. The layer estimate is
proved here on the fixed uniform induced half. None of these estimates
alone selects a new global law or exponent.

## Mixed chamber products

Write the independent chamber half as \(C\times b\), with \(C\) a
directed injective \(K_{2,2}\), \(b\) a uniform distinct pair, and
\[
 A=a\otimes1+r(\sqrt{30}\,zv^*+2we^*)+E,\qquad \|E\|\le N.
\]
At this cut the three scores pair \(a\) with \(c'\), \(b\) with
\(b'\), and \(c\) with \(a'\). Let
\(\theta=(1-q)(1-3q)(1-7q)\).

For the two core scores, the raw map
\[
 R(C;s,t)=\psi_a(s)\psi_c(t)
\]
has norm at most \(4q/\sqrt\theta\): the two independent raw pair
maps each have norm at most \(r\), and core density compression
costs \(4/\sqrt\theta\). Since
\(\sup_C\|A(C;\cdot)\|_2^2\le256a_+\), positive Gram Schur order
bounds the product map \(A R\) by
\(64q\sqrt{a_+/\theta}\). Retain the common auxiliary labels and
the exact private swap; its two product maps give
\[
 \|T[A,A]\odot H_0H_2\|
 \le \frac{4096a_+}{\theta}q.                         \tag{1}
\]

For a core/private score pair, use the reviewed residual product
constants \(R_z,R_w,R_v,R_e\), the large-diagonal constants
\[
 h_{z,0}=\frac1{\sqrt{15(1-q)}},\qquad
 h_{e,0}=\frac1{\sqrt{1-q}},
\]
the bounds \(\|z\|\le\sqrt{g_z}\), \(\|a\|_2\le a_2\), and
\(\|aU-U\|\le\delta_a\). Define
\[
\begin{aligned}
 A_{\rm raw}&=r(1+\delta_a)+qa_2,\\
 p_z&=h_{z,0}+rR_z+q\sqrt{g_z},&
 p_w&=rR_w+q,\\
 p_v&=rR_v+q,&
 p_e&=h_{e,0}+rR_e+q,\\
 T&=\sqrt{30}\,p_zp_v+2p_wp_e .
\end{aligned}
\]
The \(q\) terms restore the raw pair mean \(-q\); no further
mean correction is omitted. The six rectangle classes have bounds
\[
 A_{\rm raw}^2,\quad 2A_{\rm raw}T,\quad T^2,\quad
 \frac{2NA_{\rm raw}}r,\quad \frac{2NT}r,\quad \frac{N^2}q .
\]
Consequently
\[
 \|T[A,A]\odot H_0H_1\|,
 \ \|T[A,A]\odot H_1H_2\|
 \le (A_{\rm raw}+T+N/r)^2.                         \tag{2}
\]

Here the potentially delicate remainder/star class retains the common
labels. For \(T[E,XY^*]\), first apply the input core map
\(X(c';u)\psi_{c'}(s)\), introduce the other auxiliary label \(t\)
by bounded multiplication on the input private pair, apply \(E\)
fiberwise, multiply the output core score and average \(s\), then
apply \(Y(b;u)\psi_b(t)\). Its norm is at most
\(N p_Xp_Y\); the star coefficient and score normalization supply
\(r/q\). The pairs \((z,v)\), \((w,e)\) therefore give \(NT/r\).
The transposed placement is identical. The other five classes follow
from the same factorization by replacing one or both rectangle arms
by the rank or remainder. No arbitrary entrywise-multiplier bound
is used.

For physical compression, let \(h_-\) bound the independent-half
conditioning probability below, \(D\) be the positive old collision
price, \(\epsilon\) the old normalizer error, and \(P_j\) the positive
equal-pair spike mass for score \(j\). Either soft bound \(M_{jk}\)
above gives the normalized physical bound
\[
 \|T_0\odot H_jH_k\|
 \le\frac{M_{jk}/h_-+(2+r)^2D+
                   (P_j+P_k)/(2h_-q)}{1-\epsilon}.   \tag{3}
\]
Away from equal selected pair sets both scores are at most \(2+r\).
On the exceptional part use
\(|H_jH_k|\le(H_j^2+H_k^2)/2\) and the already priced positive
spike kernels. Formula (3) deliberately overpays any overlap.

## Exact layer mask split

Use the cyclic triangle measure and notation of
L21_PAIR_SQUARE_TILT.md. Select two distinct bases \(j,k\) and let
\(\ell\) be the omitted base. A nonempty six-cycle mask is **good**
if it contains an edge incident to base \(\ell\), and **bad**
otherwise. Exactly 60 masks are good. The three bad masks are the
nonempty subsets of the two edges \(j\to k\), \(k\to j\).
Thus the \(63^2\) two-component masks split into 3600 good/good,
360 good/bad, and nine bad/bad cases.

For a good/good mask choose one good edge per component. Each edge
has at most one endpoint among the selected score labels. Pin the
other triangle coordinates. Two Paley transforms, with the bounded
score multiplier between them or on one side, give
\[
 D^2q(2+r)^2,\qquad D=\frac4{1+q},                 \tag{4}
\]
when each score separately has four distinct labels.

The good/bad case has the same bound. After pinning all other labels,
write the good edge as \(u\to v\) and the bad edge as \(a\to b\).
The latter joins the two selected bases, so one score contains \(a\)
and the other contains \(b\). Their strict-score multiplier has the
form \(f(v,a)g(b)\) or \(f(a)g(v,b)\), or a transpose of these forms.
Each factor has absolute value at most \(2+r\). In the first form,
apply the bad Paley transform, multiply by \(f(v,a)\), and apply
the good Paley transform. In the second form the input multiplier
precedes the bad transform. These are compositions of contractions
and two Paley transforms. The one-active-vertex conditional triangle
densities cost \(D^2\). A joint eight-label injectivity mask has not
been inserted.

## All nine bad/bad patterns

Write selected output pairs \(A=(a_1,a_2)\), \(B=(b_1,b_2)\) and
input pairs \(C=(c_1,c_2)\), \(D'=(d_1,d_2)\). The two scores are
\[
 H_jH_k=\frac1q\mathbb E_{s,t}
 \psi_A(s)\psi_C(s)\psi_B(t)\psi_{D'}(t).
\]
In component \(i\), denote the edges \(a_i\to d_i\) and
\(b_i\to c_i\) by \(X\) and \(Y\). Signs do not affect the following
norm bounds on the full selected cube.

* \(XX\) and \(YY\): the unmatched input and output pair maps each
  cost \(r\); the middle two Paley transforms cost \(q\).
  After division by \(q\), the bound is \(q\).
* \(XY\) and \(YX\): transform \(c_1,d_2\) to \(s,t\); multiply by
  \(\chi(t-d_1)\chi(s-c_2)\); transform \(d_1,c_2\) to \(a_1,b_2\);
  multiply by \(\chi(s-a_1)\chi(t-b_2)\); transform \(s,t\) to
  \(a_2,b_1\). Three tensor-Paley stages cost \(q^3\), giving \(q^2\).
* Four three-edge patterns: in \(XY/X\), transform \(c_2\) to \(s\)
  and introduce \(t\) as a constant coordinate. Multiply by the input
  characters \(\chi(s-c_1)\chi(t-d_1)\chi(t-d_2)\), apply the three
  matching-edge Paley transforms, multiply by the output characters
  \(\chi(s-a_1)\chi(s-a_2)\chi(t-b_1)\), average \(s\), and transform
  \(t\) to \(b_2\). The cost is \(r^5/q=qr\). Reflections give
  the other three cases.
* \(XY/XY\): introduce \(s,t\), apply four dressed independent Paley
  transforms, and average \(s,t\). The cost is \(q^2/q=q\).

The raw pair map on the full ordered cube has norm at most \(r\);
this follows directly from
\(\mathbb E_x\chi(s-x)\chi(t-x)=1_{s=t}-q\).
No distinct-output mask was removed in these factorizations.

These nine kernels ignore the omitted triangle vertices, so they
factor through the exact directed-pair marginals. Each component
pair has density \(2/(1-q)\) relative to the full two-label cube.
The total congruence cost is \(4/(1-q)^2\). Their summed bound is
\[
 \frac{4q}{(1-q)^2}(3+4r+2q).                     \tag{5}
\]

## A full physical mixed layer norm

Retain the notation
\[
\begin{gathered}
 d_\mu=\frac8{1-q^2},\quad D\le4,\quad h_-=1-9q,\\
 b=6+51d_\mu,\quad
 n=\frac{\sqrt3+\sqrt7}{2}(1+5r)r+bq,\quad
 M_\Phi=d_\mu(1+q)^3
\end{gathered}
\]
and the positive old raw-mass lower bound \(Z_-\) from the
individual-square proof. Define
\[
\begin{aligned}
 C_{\rm nn}&=3960\cdot16(2+r)^2+
             \frac{4(3+4r+2q)}{(1-q)^2},\\
 C_{\rm sc}&=136\left(20r(2+r)+
                         \frac{16q^2}{(1-q)^2}\right),\\
 C_{\rm cr}&=[128M_\Phi+
                   56d_\mu^2(1+q)^5](2+r)^2,\\
 C_{\rm mix}&=\frac{4/(1-q)^2+4n/(1-q)+
                   C_{\rm nn}+C_{\rm sc}+C_{\rm cr}}{h_-Z_-}.
\end{aligned}                                                    \tag{6}
\]
Then the mass-one old physical root in its fixed uniform induced
layer chart satisfies
\[
 \boxed{\ \|T_0\odot H_jH_k\|\le C_{\rm mix}q\quad(j\ne k).\ }       \tag{7}
\]

To verify the remaining terms, the base raw two-score feature has
norm at most \(q\) before selected-pair density compression, giving
\(4q/(1-q)^2\). In \(N\otimes J\), the passive selected-coordinate
map has norm at most \(\sqrt{2/(1-q)}q\), because its two coordinates
have a uniform directed-pair law. The score factor \(1/q\) therefore
gives \(2nq/(1-q)\); there are two such terms.

The good-containing masks were bounded with each score strict. The
unmasked portion left to delete is \(J+N\otimes J+J\otimes N\) plus
the nine bad masks, of absolute density at most \(127+9=136\).
Before input-half conditioning, the eight single selected-cross
events have total mass at most \(8q\). Outside pair spikes, their
score product is at most \(2r(2+r)\). The four selected unordered
pair-spike events have total mass at most \(4q^2\); outside double
spikes their product is at most \((2+r)/r\). Double spikes have
mass at most \(16q^4/(1-q)^2\) and product at most \(1/q\).
These three bounds give \(C_{\rm sc}q\).

After those events are removed, the remaining positive-root cross
collisions are two twins and fourteen cross-component equalities;
the twelve off-base same-component equalities still vanish.
The earlier positive conditional row estimates give \(C_{\rm cr}q\).
The half compression costs \(h_-^{-1}\), and the old scalar
normalizer costs \(Z_-^{-1}\). This proves (7), including its
constant and marginal sectors.

All expressions in (6) have positive increasing numerators and
positive decreasing denominators in \(q,r\), after the explicit
replacement \(D\le4\). The endpoint gates \(h_->0\), \(bq<1\),
and \(Z_->0\) therefore make the bounds uniform for all larger
primes. The coefficient tends to \(271888\).

The companion checker verifies the mask partition, every required
selected-endpoint incidence, the nine auxiliary factor inventories,
the elementary Paley/pair Gram identities, and outward endpoint
values. It does not replace the operator proofs above. A new
square-of-average law still needs its own complete normalization,
positive upper price, chamber/marginal assembly, native completion,
and global scalar replay.
