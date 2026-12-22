# Soft nine-label comparison certificate

From the checkout root run

```sh
python3 -B certificates/soft_nine/verify.py
```

The verifier requires Python 3.10 or later and a C++17 compiler (default `g++`, selectable by `CXX`). It compiles both C++ programs in a temporary directory. All of its data come from the physical fold maps and the three tables in the manuscript's proposition on the soft nine-label comparisons. The calculation reuses the companion's physical chamber graphs, directed interval arithmetic, exact matrix test and finite graph-count routine. [Manuscript proposition](../../paper/sections/26a_upper_refinements.tex) · [Physical folds](../tail_repairs/tail_geometry.py) · [Count bounds](../tail_repairs/graph_counts.py) · [Star frames and matrix tests](../dense_support/prices.py) · [Interval arithmetic](../root_caps/interval.py)

The two layer positions and the six queries give six changed DD, four DS, and six SD records. The program derives each old signed cross matrix and constructs its new matrix from the printed softening factor and required entries. It prices every old and new character subset. The two independent implementations must return the same histogram indexed by matching size, internal incident-edge count, primitive multiplier, and number of soft edges. The first implementation computes reachability on the three contracted matching edges. The second tries all ordered block decompositions of sizes at most two. The complete cubic primitive requires all three matching edges and all six remaining edges in that 3×3 subgraph. The two-edge fallback includes the rectangle cost in its exponent of two. [Reachability enumeration](partition_reachability.cpp) · [Ordered-components enumeration](partition_components.cpp)

| State | Records | Old subsets per record | New subsets per record | Symmetric aggregate cap | Skew aggregate cap |
| --- | ---: | ---: | ---: | ---: | ---: |
| DD | 6 | 262,144 | 524,288 | 8.873538 | 6.087447 |
| DS | 4 | 4,096 | 262,144 | 7.193144 | 5.748158 |
| SD | 6 | 4,096 | 8,192 | 5.997372 | 5.173918 |

The complete calculation accounts for 5,857,280 subsets, including 21,908 two-coordinate and 5,834,050 three-coordinate nonstars. The remaining 1,322 are empty terms or stars. The selected physical witnesses charge zero terms at cubic multiplier six. Both enumerators charge that primitive once on a complete 3×3 test and zero times after any one of its nine edges is deleted.

The Python verifier uses the histogram to sum the nonstar bound at the stated endpoint $p=2^{47}$. It reconstructs the rational stars, checks both phase signs of the realified matrices, handles the scalar and marginal count errors, and verifies the positivity, actual-marginal repair and tensor gates. It compares the resulting directed bounds to every row of the printed per-record table, then sums the records and checks the printed aggregate caps. The extension from the endpoint uses the normalized majorants' monotonicity established in the proposition. [Verifier](verify.py)
