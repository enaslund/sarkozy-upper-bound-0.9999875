# What the Lean companion proves and assumes

For the exact published exponent, see the current list of hypotheses and the proof on the selected prime partition. The earlier target and route-specific audits below have their own hypotheses. [Theorem cited in §1.7](Supplement/PublishedResult.lean) · [Alternative middle estimate](Supplement/PublishedRetainedMiddle.lean) · [Current assumptions](PALOMAR.md)

The published cardinality theorem now derives the four-cycle estimate directly for all odd primes. The finite-field inputs imply all selected middle-prime operator estimates, including the final coherent layer. Lean also derives the ordinary and reserved upper row estimates. The two historical witness streams and the joint comparison and mean estimate at a possible first failure remain explicit hypotheses. The three literature inputs are the curve interface, Ahlgren–Ono and the BMOR progression estimate. [Elementary four-cycle theorem](Supplement/FourCycleElementary.lean) · [Selected middle operators](Supplement/SelectedMiddleAnalyticRemainders.lean)


## Earlier conditional theorem for the saving `1/100000`

The earlier theorem is
[`Sarkozy.BudgetLinks.main_goal_rebased_bl`](Sarkozy/BudgetLinks/Main.lean).
It concludes `Target.SarkozyBound TargetGoal.epsGoal`, with
`TargetGoal.epsGoal = 1/100000`. Thus its conclusion is
`s(N) ≤ C N^0.99999` for an absolute positive constant `C`.

The result is conditional on five named analytic inputs, an upper-record
coefficient table, and a value of `CompanionObligationsBL`. The latter has 31
fields, including data and side conditions as well as unproved mathematical
obligations. Counting fields is not a measure of proof completion. The Lean
definitions are authoritative; this document is a reading aid.

## Named analytic inputs

| Hypothesis | Meaning |
| --- | --- |
| `Target.Weil` | The character-sum bound used throughout the construction |
| `Target.BMOR` | The explicit Chebyshev estimate of Bennett, Martin, O'Bryant and Rechnitzer |
| `Target.ThetaSmallRR` | The small-range estimate from Ramaré–Rumely |
| `Target.MovingRoot` | The moving-root moment statement proved in the paper |
| `Target.FourCycle` | The paper's four-cycle bound, formulated in `TargetDLK.lean` |

The last two are results of the paper whose proofs are assumed in this Lean
route. Their use should not be mistaken for a formalization of the paper's
cohomological or representation-theoretic arguments. `Target.TwoVariable` and
`Target.AhlgrenOno` occur elsewhere in the library but are not hypotheses of
this earlier theorem.

## Remaining obligations

The following table summarizes the mathematical content of the structures.
Follow `CompanionObligationsBL` and its `F` field for the exact types and
quantifiers.

| Fields | Content still supplied as hypotheses |
| --- | --- |
| `UpT`, `hC`, `hCv` | Upper-record coefficients, closing-series data and the required closing inequality |
| `F.hs`, `F.ha` | Upper-block constants fit the table |
| `F.PCu` | Seven per-prime certificate families: `rootB`, `rootA`, `nonroot`, `h20lo`, `h20hi`, `h10`, `h21` |
| `F.BA` | Three block obligations concerning reference rows and layer caps |
| `F.rep` | Upper replacing laws |
| `ops` | Class savings from the envelope argument and variance steps |
| `hcomp`, `hX` | Comparison coefficients and letter totals |

In particular, `ops` contains substantial unfinished mathematics from Part V.
The presence of a Lean structure bundling these fields is not a construction
of a value satisfying them. Numerical experiments supporting an obligation
are not themselves Lean proofs of that obligation.

`CompanionObligationsBL` and `E1Closure.CompanionObligationsEC` are related by
proved maps `toEC`, `ofEC` and `nonempty_iff`. The budget formulation absorbs
the residual and energy links into `ops`; it does not remove their mathematical
content. Other theorem variants in the library can request stronger inputs
and should be read with their own signatures.

## Checked material

The finite calculation underlying the paper's LL20 and LL22 nonstar coefficients
can be reproduced with `make root-caps` from the repository root. The Lean
supplement derives `UpperCapsPaper.NonstarAnchorTables` from an accepted exhaustive forest and integer comparisons on its actual leaf records. It proves the analogous LL22 operator bounds. The default kernel build includes four representative roots and the complete nonstar families on the final two certificate columns. The unrestricted historical instances still require the full finite replay in Lean. [Historical replay scope](Supplement/README.md)
[Certificate 27.9 verifier](../certificates/root_caps/README.md)

The library includes proofs for the square-difference predicate and its
preservation, Fourier and reflection arguments, the kernel and comparison
frameworks, local graph estimates, extraction, density induction, and many
finite numerical certificates. The conclusion is connected to the explicit
remaining obligations by Lean proofs.

The formal route uses some cruder estimates and different parameters than the
paper. Its target exponent 0.99999 leaves additional room for those estimates.
It should be evaluated as a conditional companion, rather than as a
line-for-line formalization of the paper's stronger numerical theorem.

## Trust and verification

[Audit.lean](Audit.lean) checks all declarations in the `Sarkozy` namespace
against the allowed axioms `propext`, `Classical.choice` and `Quot.sound` and
prints the dependencies of the headline theorems. Explicit theorem parameters
are hypotheses, not additional Lean axioms; an axiom audit does not prove them.

[verification.json](verification.json) records the source comparison and
validation for this release. Earlier independent checks covered all 840
headline roots, including the principal theorem, on 10 November 2026.
They are reported as earlier checks, not as new independent replays of this
publication package. The NanoDa run reported no typechecker errors and one
pretty-printer error; the con-ron verified run accepted its exported
declarations. Earlier runs with a smaller root list are not used as evidence
for the final theorem.

## November 18 revision

Route B now bounds the quotient of the physical nonstar norm by `r = 1/√p`
with `C₂r + C₃r² + C₄r³`. The kernel checks 114 historical coefficient
prices from the two sets of parity sums, proves the conversion from a valid
partition to the LL20 physical operator estimate, and checks the two finite
upper price allowances used for costs and mean credits. Exhaustive replay
of the historical partitions and the directed cell integrals is external
to Lean. [Historical sums](Sarkozy/UpperCapsPaper/HistoricalSums.lean) · [Route B](Sarkozy/UpperCapsPaper/NonstarTables.lean) · [Finite allowances](Sarkozy/MainFinal/FinalUpperAssignments.lean) · [Numerical verifier](../certificates/root_caps/README.md)

The first-band star check reconstructs two physical vertex orders on each of LL20 and LL22. It proves the two star bounds and the failure of the incorrect LL20 order. The LL20 physical cap theorem uses the actual complex nonstar operator and derives its first-band bound from the historical partition input. It retains explicit coincidence and spectral inputs. The LL22 physical operator bound is also reduced to valid partition, extraction and parity witnesses at each of the 19 anchors. [LL20 physical cap](Sarkozy/UpperCapsPaper/FirstBandRouteB.lean) · [LL22 historical bounds](Sarkozy/UpperCapsPaper/HistoricalLL22.lean) The earlier `Comparison.paperMain_powerSavingBound` has a stale docstring. Its definition uses density exponent one and gives saving `1814179/142000000000`. The supplement proves the conditional endgame with density exponent `1014587/1000000`, the corresponding wrapping cost, and the exact published saving. Its physical labelling and vertex-error results also apply at every historical root threshold. [Sharp conditional implication](Supplement/RecordInduction.lean) · [Remaining hypotheses](Supplement/README.md)
