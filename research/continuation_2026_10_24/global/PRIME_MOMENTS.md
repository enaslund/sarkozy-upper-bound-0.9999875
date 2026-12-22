# A continuous exponent certificate for the exact finite prime product

For each prime `7 <= p < Q`, `p = 3 mod 4`, put
`delta_p = sqrt(p+1)/(p-1)` and `b_p = log(p)/18`.
The normalized arithmetic factor is

`G_Q(a) = product_p [1 + delta_p (exp(a b_p)-1)]`.

The code encloses the finite moments
`S_(j,k) = sum_p delta_p^j b_p^k` for `1 <= j <= 4` and
`j <= k <= 7`. Every logarithm and square root is enclosed between the
adjacent Decimal values surrounding its correctly rounded value; positive
products and sums use directed rounding at 48-digit precision. Each cutoff
also records the count, sum, last prime and SHA-256 of the complete ordered
prime list. No prime-distribution estimate enters this computation.

Let `P_j(a) = sum_p delta_p^j (exp(a b_p)-1)^j`. The identity

`(exp(y)-1)^j = sum_(k>=j) j! Stirling(k,j) y^k/k!`

has nonnegative coefficients. Its terms through degree six give a lower
bound. Since `j! Stirling(k,j) <= j^k`, the remaining terms sum to at most

`exp(j a log(Q)/18) j^7 a^7 S_(j,7)/7!`.

Indeed, for each nonnegative `y`, the exponential Taylor tail starting
at degree seven is at most `exp(j y) (j y)^7/7!`; sum this bound with
weights `delta_p^j` and use `b_p <= log(Q)/18` in the exponential.

For every `x >= 0`, integration of the finite geometric identity for
`1/(1+x)` gives

`x-x^2/2+x^3/3-x^4/4 <= log(1+x) <= x-x^2/2+x^3/3`.

Thus

`P_1-P_2/2+P_3/3-P_4/4 <= log G_Q(a) <= P_1-P_2/2+P_3/3`.

All signed substitutions use their appropriate interval endpoints. This
provides a continuous certified arithmetic factor, rather than an
interpolation between selected exponent anchors. The full index moment
is `(144 K)^(a/36) G_Q(a)` under the existing exact-contraction and
least-square-fibre proof. A new cutoff still requires a separately
reconstructed middle law, partition, and complete closing.
