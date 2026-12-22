# Certificate 27.9 — LL20 and LL22 below $2^{52}$

From the repository root, run

```sh
make root-caps
```

This regenerates the historical nonstar partition from the two physical cuts, checks its coverage and every leaf witness, evaluates all three nonstar coefficients at 19 graded anchors and five coarse anchors per cut, and verifies the 301 low-band rows and their cross-weighted refinements. It uses Python 3.10 or later and GCC's C++17 compiler with OpenMP, GMP and zlib development files on a 64-bit Linux system. Python has no third-party module dependencies. PyPy 3.10 or later speeds up the leaf checker. The driver uses it when `pypy3` is on the path and otherwise uses the invoking Python. The verification used GCC 14.2.0, CPython 3.13.5, and PyPy 7.3.19 (Python 3.11.11). Allow several hours for the full check, depending on hardware and interpreter.

The default is four concurrent shards. Set `ROOT_CAP_WORKERS` to change it. The driver creates its temporary files under `TMPDIR` and removes each shard's histogram after summation. To choose a leaf-checker interpreter explicitly, run `python3 -B certificates/root_caps/verify.py --workers 4 --checker-python /path/to/pypy3`.

For a shorter calculation using the supplied exact integer sums, run

```sh
make root-cap-rows
```

This checks the vertex factors, endpoint bounds, Schur witnesses, both star orders, coincidence terms, interpolation and block caps. The full command additionally proves the connection between the supplied integer sums and an exhaustive partition.

## The vertex orders

The half vertices are numbered from zero by lexicographic order of the two chamber coordinates followed by the layer. Each support uses its greatest vertex in the chosen order. Proposition 15.26 applies for every fixed order. Lemma 15.29 identifies the centered sum and the mean with quantities of the same star function, so Theorem 14.27 permits independent choices for these two estimates. The certificate records the centered-norm permutation and the partition generator's relabeling for each cut. For the mean, both cuts use decreasing internal degree with ties broken by increasing vertex index. The verifier compares the norm permutations with those printed in the manuscript. [Vertex orders](data/orders.json) · [Certificate 27.9](../../paper/sections/25_upper_reference.tex)

At the first band $X=167\cdot2^{40}$, set $r=X^{-1/2}$. On LL20 the assigned nonstar term gives $N_{\rm ns}/r=12714.55076560\ldots$. The norm permutation gives $M_\star/r=3126.82962347\ldots$, $g=12846.88753069$, and $B_{\rm top}=252264338.179838695\ldots$. The block cap rounded upward is $12847.187931$. The cross-weighted coefficient is $12605.979566$. Using the degree order also for the norm would give $B_{\rm top}=260355881.117941669\ldots$.

## Coverage, witnesses and arithmetic

1. Construct the signed physical root, its half graph and its reflection. Check the cross signs and Gram matrices against the Lean tables and the graph passed to the generator against the physical cut under the recorded relabeling. [Physical geometry](geometry.py)
2. Fix the column-major ordering of the cross edges. Every nonstar has a first present edge. If a disjoint present edge exists, its first occurrence and the decisions on the two possible connecting edges give a unique initial class. Otherwise the first further present edge in the row and the first in the column give its class. Check all pairwise intersections of the resulting cylinders, disjointness from the terminal stars, and their exact Boolean masses. [Initial classes](partition.py) · [Pairwise intersection test](check_cylinders.cpp)
3. The class-selection lists assign each initial class to exactly one of two refinement settings. The generator uses floating-point arithmetic to select witnesses. An independent checker verifies the complementary children at each split, the mass at each class end, and each leaf's decided matching rectangle, strongly connected components, covering sets, exponent and four insertion orders. Compare every checked signature and multiplicity with the shard histogram. [Generator](generate_tree.cpp) · [Tree checker](check_tree.py) · [Histogram comparison](check_shard.py)
4. Obtain the vertex factors from the physical graph by the formulas preceding Corollary 16.11. Check the monotone-signature inequalities and each upward integer square-root factor on the $2^{-48}$ grid. Sum the checked histograms with arbitrary-precision integers, separately for even and odd exponents of $\sqrt{2}$. Compare their totals with the two supplied files of integer sums. Compute directed coefficient bounds and the common-factor log-convex interpolation using interval arithmetic. [Vertex and coefficient bounds](coefficients.py) · [Integer sum](sum_coefficients.cpp) · [Interval arithmetic](interval.py)
5. Derive the two star bounds, the ordered single- and multiple-coincidence bounds and the soft frame error. At each frame anchor, verify the rational Schur test by exact integer elimination. The two signs are complex conjugates. Form the normalizer, round $g$ upward to $10^{-8}$, use this $g$ in the positive envelope, and round $d$ upward to $10^{-6}$. The row comparison includes the refined $d'$ used by the final reference weights. The final line applies equation (33.5) to the printed outward bounds in Table 13. The finite upper symmetric and skew assignments are independently checked from the cell formula at the final exponent on all 310 bands. The other inputs to that table appear elsewhere in the paper. [Spectral bounds](spectral.py) · [Band calculations](verify.py) · [Direct final-exponent pricing](prices.py) · [Recorded bands](data/bands.txt)

The final weight factors are recomputed from the original completion records in the Lean companion. All 105 completion and domination inequalities are checked with exact rationals on each of the 301 affected bands. [Completion verifier](completion.py)

| Cut | Cross edges | Initial classes | Verified leaves | Nonstar coefficient bounds |
|---|---:|---:|---:|---:|
| LL20 | 384 | 109,200 | 69,604,434 | 57 |
| LL22 | 360 | 92,484 | 38,652,350 | 57 |

The `*_refine_factors.txt` files guide the partition search. The `*_factors.txt` files are the 19 sets of rigorous integer factors validated against the graph and used to price the leaves. The Lean proposition `NonstarAnchorTables` states the analytic bound whose finite inputs this calculation verifies. The Lean companion's `F3Kernel` uses its own partition.

The same checked leaf stream prices the five coarse grids for Certificate 27.11, including its separate calculation at the common threshold $2^{52}$. [High Route A verifier](../high_roots/README.md)

### Replaying the low and high grids in Lean

The following example regenerates two adjacent physical root classes for each cut, checks each class in the pinned Lean kernel, and joins the resulting spans. Each span certifies the physical key interval, mass, and all 144 integer sums (24 anchors, three witness sizes, two parities). From the repository root, use the Linux and compiler dependencies above and the Lean toolchain in `lean/lean-toolchain`.

```sh
(cd lean && lake build Supplement.SelectedUpperRootHistoricalGrid)
work=$(mktemp -d)
for cut in LL20 LL22; do
  dir="$work/$cut"
  python3 -B lean/Supplement/compact_historical_prefix.py --cut "$cut" \
    --roots-per-batch 1 --stop 2 --output "$dir/packets"
  (cd lean && lake env python3 -B Supplement/check_historical_spans.py \
    --packets "$dir/packets" --output "$dir/verified" --stop 2)
  (cd lean && lake env python3 -B Supplement/join_historical_spans.py \
    --packets "$dir/packets" --verified "$dir/verified" --output "$dir/joined" --stop 2)
done
```

The source release contains proofs for the first 96 classes and the terminal four columns of each cut. A full replay of the intervening classes is substantially more expensive than `make root-caps`. The following commands describe that outstanding kernel calculation. They use `$HOME/sarkozy-historical-gap-replay` for persistent storage. Set `SARKOZY_REPLAY_DIR` to choose a different directory. Start with an empty directory on the first run. The generator orders classes by their physical keys and uses 16 per batch. Batch 5 supplies the predecessor key for batch 6. The exclusive stop is 6,768 for LL20 and 5,725 for LL22.

```sh
mkdir -p "${SARKOZY_REPLAY_DIR:-$HOME/sarkozy-historical-gap-replay}"
work=$(cd "${SARKOZY_REPLAY_DIR:-$HOME/sarkozy-historical-gap-replay}" && pwd)
for cut in LL20 LL22; do
  case "$cut" in LL20) stop=6768 ;; LL22) stop=5725 ;; esac
  dir="$work/$cut"
  python3 -B lean/Supplement/compact_historical_prefix.py --cut "$cut" \
    --before-column 32 --roots-per-batch 16 --start 5 --stop "$stop" --output "$dir/packets"
  (cd lean && lake env python3 -B Supplement/check_historical_spans.py \
    --packets "$dir/packets" --output "$dir/verified" --start 6 --stop "$stop")
  (cd lean && lake env python3 -B Supplement/join_historical_spans.py \
    --packets "$dir/packets" --verified "$dir/verified" --output "$dir/joined" \
    --start 6 --stop "$stop" --close-gap)
done
```

A successful final command writes `LL20HistoricalGap.lean` or `LL22HistoricalGap.lean` and its compiled module. Its public theorem `Sarkozy.Supplement.PartitionData.LL20HistoricalGap.paid` (or the LL22 counterpart) checks the exact remaining mass, the boundary with the terminal columns, and every low and high allowance. The short example proves only its two-class spans. The complete kernel replays of the intervening classes are outstanding. Keep the locally generated packet and verification directories to resume interrupted work. [Span checker](../../lean/Supplement/check_historical_spans.py) · [Ordered assembly and final checks](../../lean/Supplement/join_historical_spans.py)

### Recomputing Table 13

The row verifier also recomputes the four middle mean allocations, the finite-upper mean allocation and its error, the positive costs, and every one of the 18 displayed inequalities. The same finite allowances enter the symmetric, skew, matching and mean terms. The final addition from the printed bounds gives 0.99999977088065625. The calculation before that rounding gives an interval beginning 0.99999977086164906308. [Terminal scalar calculation](closing.py) · [Thirteen input intervals](data/closing_inputs.json)

The input intervals contain the first-stage bound and price, variance and total discount, conductor moment, the three price subtotals with the finite upper contributions removed, the three middle resources, the native one-block mean and the first-stage mean error. They are upstream inputs to this portable final calculation. Run [`make closing`](../../research/README.md) to compute the intervals from the supplied construction and check the extract on a 40-decimal grid. The exhaustive root and direct finite price calculations run from their own physical inputs.
