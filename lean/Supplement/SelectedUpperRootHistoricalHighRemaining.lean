module

public import Supplement.SelectedUpperRootHistoricalQuote20
public import Supplement.SelectedUpperRootHistoricalQuote22

/-! The exact high-anchor allowance left after the four verified columns.
Only the missing prefix is supplied in the final high-prime operator bound. -/
@[expose] public section
namespace Sarkozy.HistoricalHigh

open F3Kernel HistoricalFull HistoricalAssembly HistoricalForest Labellings SpectralD
open Supplement.AnchorPrice HistoricalFull.FourColumns

noncomputable def suffixPrice (c : Cut) : Repricing (suffix c) := match c with
  | .ll20 => quote20 | .ll22 => quote22

noncomputable def remaining (c : Cut) (j : Fin 5) (i : Fin 3) (b : Bool) : ℕ :=
  budget c j i b - (suffixPrice c).amount j i b

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem suffix_within (c : Cut) : ∀ j i b, (suffixPrice c).amount j i b ≤ budget c j i b := by
  cases c <;> decide +kernel

theorem operator_of_remaining (c : Cut) (j : Fin 5) {mid : ℕ} {prior : List CertificateChunk} {t : Table}
    (v : Verified c 0 mid (remainingMass c) prior t) (ordered : mid ≤ startKey)
    (hpref : ∀ i b, charge c j i b (chunksOutputs (constants c) 0 prior) ≤ remaining c j i b)
    {p : ℕ} [Fact p.Prime] (w : WeilBound (ZMod p)) (h4 : Extraction.FourCycleBound p)
    (hp : anchor j ≤ p) (hne : (injLabellings (ZMod p) (physical c).G).Nonempty) :
    let D := physical c
    let B := polynomial c j (Real.sqrt p)⁻¹
    ‖LinearMap.toContinuousLinearMap (Cx.nsOp D hne)‖ ≤ B ∧
    ‖LinearMap.toContinuousLinearMap (Cx.kernelOpC (D.halfLaw hne).weight
      (Cx.nsKer (p := p) D))‖ ≤ B := by
  apply operator_of_prefix c j v ordered _ w h4 hp hne
  intro i b
  rw [(suffixPrice c).correct mid (ordered.trans (starts_after c))]
  have h := hpref i b
  have hs := suffix_within c j i b
  unfold remaining at h
  omega

end Sarkozy.HistoricalHigh
