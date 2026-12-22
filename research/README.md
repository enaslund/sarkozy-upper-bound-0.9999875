# Reproducing the numerical argument

The commands below run from this checkout. The dated directories preserve
the relative imports used in the computations. The [release inventory](../release-manifest.json)
binds the scripts, construction data, Lean sources and manuscript to one release.
The [manuscript](../paper/main.pdf) explains the analytic estimates that justify
using these numbers.

## Start with the final inequality

`make root-cap-rows` uses the supplied integer sums for the two root cuts.
It checks all 602 original low-band bounds and their 602 refinements,
recomputes the finite upper prices on 310 bands, and evaluates the
[18 entries of Table 13](../paper/four_routes_ledger.tex) from
[13 intervals](../certificates/root_caps/data/closing_inputs.json).
With the printed outward bounds it gives $\Theta<0.99999977088065625$.

## Reconstruct the thirteen intervals

`make closing` runs two calculations from the included data. The
[driver](epsilon_2026_10_29/verify.py) writes intermediate results to
a fresh temporary directory under `_build/` and removes it on exit.
The [prefix check](epsilon_2026_10_29/check_prefix.py) re-sieves the
primes below 19,951,586 and compares all [conductor moment intervals](continuation_2026_10_24/global/PRIME_MOMENTS.md)
at this cutoff. The [middle check](four_routes_2026_10_26/dense_moments/check_middle_histogram_independently.py)
regroups the histogram and verifies the 553 density inequalities.

1. The [first root calculation](epsilon_2026_10_29/cross_weighted_roots.py)
   and the [independent check](epsilon_2026_10_29/check_cross_weighted.py)
   reconstruct the reference weights and check 105 inequalities on each of 310 bands.
2. The [first assembly](epsilon_2026_10_29/evaluate.py) evaluates the
   [selected construction](four_routes_2026_10_26/pricing/design_final.json)
   at $a=1814179/2000000000$, $K=863660$ and $\vartheta=1014587/1000000$.
   The older parameter values in the data describe the construction before
   repricing. The [independent assembly](epsilon_2026_10_29/check_closing.py)
   reconstructs the middle prices, upper costs and signed mean credits
   and checks 192 residual inequalities and 36 pure-word inequalities.
   The calculations share construction data and mathematical premises.
3. The [interval comparison](epsilon_2026_10_29/check_closing_inputs.py)
   checks that the outward enclosures on the $10^{-40}$ grid agree
   with the JSON read by Lean and the [portable final calculation](../certificates/root_caps/closing.py).
   The [table checker](reviews/2026_11_21/check_tables.py) compares 1,881
   printed values across 33 middle pieces. The [ledger generator](epsilon_2026_10_29/write_paper_values.py)
   checks the exact fraction and the rounded entries against the TeX.

Before applying the joint mean credits, the independent calculation
prints `closes False` for the intermediate estimates. The final calculation
subtracts the credits and checks the overlap of both enclosures.
The result is near
$0.99999977086164906$. The proof needs $\Theta<1$. The saving is
$a/(72-\vartheta)=1814179/141970826000$.

## Check the input data

| Command | What is recomputed |
| --- | --- |
| `make root-caps` | [Historical root partitions](../certificates/root_caps/README.md), including 69,604,434 LL20 leaves, 38,652,350 LL22 leaves and their integer sums |
| `make middle-check` | [Selected histogram](../lean/Supplement/check_selected_histogram.py) from the prime sieve, compared with the original CSV and Lean tables, and [restoration witnesses](../lean/Supplement/generate_restoration_census.py) |
| `make dense-caps` | [Dense LE and EL comparisons](../certificates/dense_support/README.md) |
| `make high-caps` | [High roots and nonroot spectra](../certificates/high_roots/README.md) |
| `make soft-nine` | [Sixteen nine-label comparisons](../certificates/soft_nine/README.md) |
| `make tail-repairs` | [All 94 tail repair coefficients](../certificates/tail_repairs/README.md) |

`make verify` combines the closing and local checks using the grouped root sums
and selected histogram. `make verify-full` also recomputes those inputs.
For the separate comparison in Appendix F run
`python3 -B analysis/openai_constant/compute_openai_constant.py`.

These checks verify finite statements from the supplied construction and
witness data. They do not check the analytic proof or the external theorems.
The [Lean guide](../lean/README.md) lists the formal hypotheses. Earlier
research checkpoints and exploratory scripts mentioned in Appendix D are
outside this release.
