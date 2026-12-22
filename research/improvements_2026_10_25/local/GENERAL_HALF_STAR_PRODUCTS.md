# General half-star products and the remaining rooted covariance

This is a proved operator module on the actual six-distinct-label
chamber half. It extends the product lemma in
COHERENT_HIGHER_STAR_ONE_CUT.md. It does **not** prove the all-chamber
coherent-square law or its formal variance model after acceptance.

Let \(p\equiv3\pmod4\), \(q=p^{-1}\), \(r=\sqrt q\). The half is
\(x=(a_0,a_1,b_0,b_1,c_0,c_1)\), all distinct, with every \(a_i\to c_j\).
Its measure \(\mu\) is uniform on this set. Relative to the six-label
cube its density is
\[
 D_6={16\over
 (1-q)(1-3q)(1-7q)(1-4q)(1-5q)}=O(1).
 \tag{1}
\]
All assertions below are uniform as \(p\to\infty\). Constants depend
only on the fixed finite coefficient matrices, never on \(p\).

## 1. The product lemma

For a nonempty support \(S\subseteq\{0,\ldots,5\}\), put
\[
 \psi_S(s,x)=\prod_{i\in S}\chi(s-x_i),\quad
 m_S(x)=\mathbb E_s\psi_S(s,x),\quad
 U_S=(\psi_S-m_S)/r.
\]
The input of \(U_S\) is \(H=L^2_0(\mathbb F_p)\), with uniform
probability. The actual common-star theorem gives \(\|U_S\|=O(1)\).
For singletons this is a coordinate isometry composed with \(P/r\).

For nonempty \(S\) and \(|T|\ge2\), form the pointwise product map
\[
 {\cal P}_{ST}:H\otimes H\longrightarrow L^2(\mu),\qquad
 {\cal P}_{ST}(x;s,t)=U_S(x;s)U_T(x;t).
\]
With
\[
 e_0(s,t)={p1_{s=t}-1\over\sqrt{p-1}},
\]
there is the exact orthogonal-input decomposition
\[
 {\cal P}_{ST}=h_{ST}e_0^*+R_{ST},\qquad R_{ST}e_0=0,
 \qquad \|R_{ST}\|=O(1),
 \tag{2}
\]
where
\[
 h_{ST}(x)=
 {\mathbb E_s[(\psi_S-m_S)(\psi_T-m_T)]
       \over r\sqrt{1-q}}
 ={1_{S=T}\over r}+O(1)
 \tag{3}
\]
pointwise. The final \(O(1)\) is square-affine invariant. Shared
singleton/singleton products are excluded.

Here is the proof, including all distinctness restrictions. Let
\(Df(s,t)=\sqrt p\,1_{s=t}f(s)\), and project its output to \(H\otimes H\).
The resulting \(D_H\) satisfies
\[
 D_H^*D_H=(1-2q)P_H+(1-q)J.
 \tag{4}
\]
On the orthogonal complement of its range, auxiliary inputs have
zero row and column sums and vanish on \(s=t\). Auxiliary centering
therefore drops from the product kernel. If \(S\ne T\), choose two
different output coordinates for which the induced graph to \(s,t\)
is a matching or a three-edge path. This includes nested supports:
take a coordinate in the difference and a coordinate in the smaller
support. Two Paley transforms give norm \(q\), with a bounded middle
multiplier in the path case.

If \(S=T\), select two coordinates in their common support. Keep
both their output distinctness and \(s\ne t\) inside the inherited
restricted \(K_{2,2}\) kernel, whose probability norm is at most \(2q\).
All other output coordinates are fixed first. Excluding them from
the chosen two coordinates gives separate output projections.
Their characters are bounded auxiliary multipliers. Thus no coupled
injectivity mask is deleted. Compression to \(\mu\) costs at most
\(\sqrt{D_6}\). Division by \(r^2=q\) proves the off-diagonal bound.

On the mean-zero part of the diagonal range, cancel repeated roots.
The main kernel is the star on \(S\mathbin\triangle T\), divided by
\(r\); when the difference is empty its constant is annihilated.
Every removed root contributes \(qV_i/r=rV_i\). The remaining
centering terms have bounded norm, since \(m_S,m_T=O(r)\) pointwise
and every unnormalized star has norm \(O(r)\) on mean-zero labels.
The inverse in (4) is uniformly bounded. On the constant diagonal
vector, (3) follows exactly. If \(S=T\), the numerator is
\(1-|S|q-m_S^2=1+O(q)\). Otherwise the symmetric-difference Weil
bound, at most six roots, gives \(O(r)\). This proves (2).

This proof allows supports crossing between core and private labels.
It is not restricted to the eleven core supports.

## 2. An exact square reduction for an arbitrary higher-star score

Index all 57 supports of size at least two. Let \(C\) be any fixed
real symmetric \(57\times57\) matrix, and put
\[
 {\cal H}(x,y)=r\sum_{S,T}C_{ST}
                 \mathbb E_s U_S(x;s)U_T(y;s).
 \tag{5}
\]
Use the product synthesis with rows indexed by ordered pairs \(S,V\).
The coefficient operator on those indices is \(C\otimes C\), and
it acts as the identity on the two auxiliary labels. Consequently
the two terms in (2) do not mix, and the pointwise square is exactly
\[
 {\cal H}^{\,2}
   =q\,h(C\otimes C)h^*
       +q\,R(C\otimes C)R^*.
 \tag{6}
\]
Here \(h_{SV}=1_{S=V}/r+b_{SV}\), with every \(b_{SV}=O(1)\)
pointwise, and \(\|R\|=O(1)\).

Writing \(\sigma=\operatorname{tr}(C^2)\), the first term in (6) is
\[
 \sigma J+r(1\otimes d+d\otimes1)+q B,
 \tag{7}
\]
where \(d\) is a bounded invariant function and \(B\) is a finite
sum of outer products of bounded invariant functions. Thus
\[
 Q{\cal H}^{\,2}Q=O(q)
 \tag{8}
\]
on the unrooted actual half. Neither \(C\) nor \({\cal H}\) is
required to be positive semidefinite. The accepting weight
\(\eta+(1+t{\cal H})^2\) is positive regardless.

## 3. What acceptance still requires

Let \(K\) be the old mass-one accepting root operator on this fixed
half, with the already proved full \(\|K-J\|=O(r)\).
The first term of (6), after pointwise multiplication by \(K\),
satisfies
\[
 Q\{K\odot[qh(C\otimes C)h^*]\}Q
       =\sigma QKQ+O(q).
 \tag{9}
\]
Indeed the terms in (7) are finite sums of \(M_fKM_g\).
The leading \(J\) in the one-sided terms is killed by ordinary
centering; the remaining \(K-J\) is \(O(r)\). The \(qB\) terms are
bounded by the full norm of \(K\).

The exact remaining obligation is
\[
 q\,Q\{K\odot[R(C\otimes C)R^*]\}Q.
 \tag{10}
\]
A bound \(O(q)\) for (10) does **not** follow from \(\|R\|=O(1)\):
the accepting kernel is not a positive-semidefinite Schur
multiplier of uniformly bounded norm. Nor may one drop its
cross-injectivity mask inside an oscillatory norm.

For a score supported wholly in the core, the whole-rectangle
factorization in COHERENT_HIGHER_STAR_ONE_CUT.md bounds (10).
For a general support crossing core and private coordinates that
factorization no longer separates. Expanding the exact rectangle
\[
 A=a\otimes1+r(\sqrt{30}Zv^*+2we^*)+E
\]
shows in particular triple product maps
\[
 Z(C;u)e(b;v)R_{SV}(C,b;s,t)
\]
with shared auxiliary labels on opposite sides. Bounding each
factor by its row norm loses powers of \(r\). An explicit
shared-label factorization or an additional rooted kernel theorem
is required. The 78-orbit SDP and sampled feature compressions in
this directory do not supply that theorem.

The adjacent checker enumerates every support pair in (2), verifies
the selected two-coordinate graph type, and checks (4) and the
coefficient identity in (7) exactly. Those finite gates verify
the module's algebra; they do not assert a bound for (10).
