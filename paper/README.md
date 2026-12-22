# Reading the paper

For Hexagon, upload **[hexagon-standalone.tex](hexagon-standalone.tex)**.
Its matching [PDF](hexagon-standalone.pdf) restores the clickable contents,
bookmarks, cross-references, citations and external links from `main.pdf`,
while retaining the compilation and Unicode text-extraction fixes.
The archived basic export predates the November 18–19 mathematical corrections.
Use the current standalone export above for submission. [Build instructions](PUBLICATION.md) · [Archived source](hexagon-standalone-basic-file.tex) · [Archived PDF](hexagon-standalone-basic-file.pdf)

The downloaded `hexagon-preview-026c6d05e1a9.pdf` is historical diagnostic
evidence: it lacks the Unicode repair and does not match the current local PDF.

[main.pdf](main.pdf) is the complete manuscript. The TeX entry point is
[main.tex](main.tex). The single-file export
contains the full paper, bibliography and vector diagram and initializes
references from the verified build to reduce compilation passes.
[hexagon-source.zip](hexagon-source.zip) retains the modular sources and figure.

| Part | Content |
| --- | --- |
| I | Main result, proof outline and local construction |
| II | Analytic framework, reflection positivity and the square kernel |
| III | Comparison theorem and its estimates |
| IV | Counting, correlations, spectra, character sums and extraction |
| V | Construction, local estimates, density induction and final closing |
| VI | Development, obstructions and scope of the argument |
| Appendices A–F | External inputs, finite Peyre theorem, kernel proof, certificates, data and the earlier OpenAI exponent |

The numerical conclusion for the main theorem is assembled in
[32_four_routes_closing.tex](sections/32_four_routes_closing.tex).
Earlier numerical tables describe intermediate constructions and are retained
as part of the manuscript. Source filenames retain their existing numbering;
the input order in `main.tex` determines the printed order.

Run `make verify` in the repository root to compute the thirteen input
intervals for Table 13 from the supplied construction data, check the printed
tables and repeat both closing calculations. Run `make root-caps` to regenerate
the historical nonstar partitions behind the grouped integer sums.
[Verification guide](../research/README.md) · [Certificate 27.9](../certificates/root_caps/README.md) · [Lean companion](../lean/README.md)

The dated paths in Appendix D describe the development of the proof. The
companion includes the calculations needed for the current exponent.
Historical checkpoints have their own data and separate verification records.

See [PUBLICATION.md](PUBLICATION.md) for build and upload instructions.
