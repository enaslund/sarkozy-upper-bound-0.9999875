# An upper bound for square-difference-free sets

[Eric Naslund’s paper](paper/main.pdf) proves that if $A\subseteq\{1,\ldots,N\}$
has no two distinct elements differing by a square, then

$$|A|\le C N^{1-1814179/141970826000}\le C N^{0.9999873}.$$

The repository name uses the weaker exponent $0.9999875$. The paper
uses the cyclic construction with 72 slots and 863,660 intervals.

## Reading the proof

| Material | Entry point |
| --- | --- |
| Written proof | [612-page PDF](paper/main.pdf) · [Reading guide](paper/README.md) · [Introduction](paper/sections/01_introduction.tex) |
| Corrections to Certificate 27.9 | [Vertex orders, partitions and first LL20 row](certificates/root_caps/README.md) |
| Joint mean estimate and numerical conclusion | [Signed allocation](paper/sections/24a_joint_mean.tex) · [Final closing](paper/sections/32_four_routes_closing.tex) · [Table 13](paper/four_routes_ledger.tex) |
| Reproduction from the included data | [Verification guide](research/README.md) |
| Lean theorem and its assumptions | [Cardinality theorem](lean/Supplement/PublishedResult.lean) · [Lean guide](lean/README.md) · [Detailed hypotheses](lean/PALOMAR.md) |
| Typesetting and single-file submission | [Standalone TeX](paper/hexagon-standalone.tex) · [Source ZIP](paper/hexagon-source.zip) · [Build instructions](paper/PUBLICATION.md) |

### What changed since the November 12 companion

The earlier paper specified decreasing internal degree for a star norm in
Certificate 27.9. That order gives $B_{\rm top}\approx260{,}355{,}881$
on the first LL20 band, above the stated cap of $252{,}265{,}000$.
The corrected [norm order](certificates/root_caps/data/orders.json) gives
$252{,}264{,}338.179839$ after rounding up. The mean uses the degree order.
The companion now supplies the historical LL20 and LL22 partition generators,
leaf checks and exact integer sums. The revision also corrects the
[comparison proof](paper/sections/11_comparison_proof.tex),
[restoration](paper/sections/22_variance.tex) and
[density induction](paper/sections/31_density_induction_upgrade.tex).
The exponent is unchanged.

**The Lean proof is conditional.** It derives the exact exponent above
from the [literature inputs and two certificate acceptances](lean/Supplement/PublishedAssumptions.lean)
and a [joint estimate for the comparison and mean energies at a possible first failure](lean/Supplement/PublishedResult.lean).
The certificate checks run externally. Their full replay in the Lean kernel
and the formalization of the remaining energy estimate are outstanding.
Section 1.7 relates this hypothesis to the paper’s joint estimate in §33.
See the [trust map](lean/TRUST_MAP.md)
for the separate, earlier reductions.

## Reproduce the results

Run from the repository root with Python 3.10 or later and assertions enabled.
The numerical checks use the standard library. Some require a 64-bit Linux
system with GCC, OpenMP, GMP and zlib development files. Poppler is needed
for the release check. The paper build uses TeX Live and Python `pikepdf`.

```sh
make check          # Verify files, hashes, local imports, links, PDFs and source ZIP
make root-cap-rows  # Check the two cuts from supplied sums and reproduce Table 13
make closing        # Reconstruct all 13 input intervals and run both scalar calculations
make verify         # Run the closing, row checks and the other finite certificate families
make verify-full    # Also regenerate all LL20/LL22 leaves and sieve the middle blocks
make paper          # Rebuild and independently compile both TeX exports
```

The exhaustive checks can take hours. See the [verification guide](research/README.md)
for individual commands. For Lean, install the [pinned toolchain](lean/lean-toolchain)
with Elan, then run

```sh
(cd lean && lake exe cache get)
make lean-check
make lean-cache-check
```

The [release manifest](release-manifest.json) lists the files and SHA-256
hashes. Maintainers should run `make manifest` and `make check` after
intentional changes.

## License and citation

The paper, original code and documentation are licensed under
[Apache 2.0](LICENSE). [NOTICE](NOTICE) and [lean/NOTICES.md](lean/NOTICES.md)
give third-party attribution. See [CITATION.cff](CITATION.cff) for citation
metadata and the first page of the paper for the AI-use disclosure.
