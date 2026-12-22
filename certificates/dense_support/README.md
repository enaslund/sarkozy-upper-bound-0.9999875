# Dense LE and EL comparison certificates

Run the following command at the checkout root with Python 3.10 or later and a C++17 compiler available as `g++`.

```sh
python3 -B certificates/dense_support/verify.py
```

The replay reconstructs the physical field graphs and query projections, then checks the nonstar extraction and both Schur coincidence estimates in Corollary 16.17(d). It uses the complete 74-pair mask for all four new LE components and the 78-pair mask for the new EL law. Each old law has 72 cross pairs.

| Field and mask | Compressed classes | Verified leaves |
|---|---:|---:|
| LE old | 3,024 | 183,968 |
| LE new | 3,245 | 202,163 |
| EL old | 3,024 | 184,112 |
| EL new | 3,699 | 242,812 |

The shared C++ search streams each proposed decision tree to the independent Python checker in `../root_caps`. The checker reconstructs the initial classes, tests every split, verifies each matching, cover, four orders and leaf factor signature, and compares the resulting histogram with the producer. The SHA-256 digests in `witnesses.json` identify the historical uncompressed histograms. The optional argument `--checker-python /path/to/pypy3` selects the interpreter for the leaf checker.

At the two extraction anchors the replay bounds each square root of a vertex factor from above on the original denominator grid of 2⁴⁸. It sums the resulting integer products separately for the two exponent parities. The signed star matrices use rational positive-semidefiniteness tests. Outward interval arithmetic evaluates all normalization, count-order, marginal, additive repair and block gates. The final tests compare both EL prices and both LE mixture vectors to their recorded ceilings and check the selected rows and displayed remainder bounds against the manuscript.

Lean proves the nonstar bound for each valid leaf of a loop-free physical mask in `sk_dense_nonstar_leaf`. The theorem uses the mask's two sets of free partners and the four insertion orders. It absorbs each orientation sign into the corresponding soft coefficient. The geometric-mean collision estimate for an arbitrary mask is `sk_soft_collision_two_sided`. The replay instantiates the finite data, checks that the four physical masks are loop-free, and evaluates the numerical bounds. [Lean proofs](../../lean/Sarkozy/ExtractionK/TwoSided.lean)
