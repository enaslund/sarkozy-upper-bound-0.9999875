# Lean companion for the published exponent

The theorem [`cardinality_of_first_failure`](Supplement/PublishedResult.lean) cited in §1.7
proves the paper’s bound $|A|\le C N^{1-1814179/141970826000}$ for every
square-difference-free $A\subseteq [1,N]$ under three explicit hypotheses.

1. [`Literature`](Supplement/PublishedAssumptions.lean) supplies the curve and sheaf results, the Ahlgren–Ono estimate and the explicit progression estimate modulo four.
2. [`HistoricalCertificates`](Supplement/PublishedAssumptions.lean) supplies accepted witnesses for LL20 and LL22. The kernel proves what an accepted witness implies. The complete partition calculations run externally.
3. [`FirstFailureEnergy`](Supplement/PublishedResult.lean) bounds the comparison loss and the two mean energies jointly at each possible first failure of the induction. It uses the [Table 13 coefficient](Supplement/SelectedClosingTable13.lean) $H=0.735207460597109375$. See the [joint mean argument](../paper/sections/24a_joint_mean.tex) and [final closing](../paper/sections/32_four_routes_closing.tex).

The alternative theorem [`cardinality_of_retained_middle`](Supplement/PublishedRetainedMiddle.lean)
requires a separate estimate for the middle contribution with allowance
$44.579453384831$. The paper uses the joint estimate throughout the final closing.

Lean constructs the eight
corrected LR/RL laws, proves both signed prices for every selected prime,
and checks all 35 parts of the prime histogram. The [reviewer’s guide](PALOMAR.md)
details these results and the outstanding obligations.

## Reproduce the checks

The release pins Lean and its dependencies. With the pinned toolchain available, run from the repository root.

```sh
(cd lean && lake exe cache get)
make lean-check
make lean-cache-check
make root-caps
```

The first command downloads the pinned mathlib build cache. `make lean-check` builds the project and audits the proof declarations. The permitted primitive axioms are `propext`, `Classical.choice` and `Quot.sound`. `make lean-cache-check` verifies the release cache against Lake’s source and output hashes. `make root-caps` regenerates both complete historical partitions and checks the published rows. The verification guide also explains how to reproduce the compiled Lean replay and check particular theorems with independent proof checkers. [Verification guide](PALOMAR.md) · [Historical certificate](../certificates/root_caps/README.md) · [Toolchain](lean-toolchain) · [Dependency revisions](lake-manifest.json)

The three files ending in `Challenge.lean` are statement templates for
independent comparison. Each contains a `sorry` placeholder. Their paired
`Solution.lean` files supply the proofs. The theorem libraries do not import
the challenge templates. An axiom audit checks the proof terms while the
mathematical hypotheses above remain arguments to the theorem.

## Verification and attribution

The verification record dates each release check and identifies the theorems and dependencies checked independently. The square-difference predicate and both target exponents are defined in the core library. [Verification record](verification.json) · [Mathematical target](Sarkozy/Target.lean) · [Supplementary results](Supplement/README.md)

The release includes material adapted from the OpenAI proof. Attribution and licensing apply as described in the accompanying notices. [Notices](NOTICES.md) · [Upstream license](LICENSE.openai) · [Repository license](../LICENSE)
