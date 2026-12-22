module

public import Supplement.PhysicalSelectedJointHeadroom
public import Supplement.PhysicalSelectedJointSpectralAllocation

/-! Comparison of physical allocations at their exact matching credits and
at the certified lower prices from the same seven tilted chamber rows. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair

open Sarkozy.TheoremC Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.BlockFrame Sarkozy.BlockSpecPaper
  Sarkozy.RecordInduction.Production Sarkozy.RecordInduction.BlockClosing Sarkozy.MainAnchor Sarkozy.MainTarget
  Sarkozy.FirstStagePaper Sarkozy.EnvelopeEnergiesPaper Sarkozy.SignedComponents ChosenMiddle

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A) (g : FoldGrams hW A)
local notation "Native" => signedMiddleRefinements (hMR := hMR) (hFour := hFour) U (sideInputs hW A g)
variable {d : LedgerInputs.Channel → ℝ} (K : ComplementBounds (prefixOnly (blockRefinement (refinementOfMiddle
  (U.toPrefix (hMR := hMR) (hFour := hFour) prices)
  (signedMiddleRefinements (hMR := hMR) (hFour := hFour) U (sideInputs hW A g))))) d)

/-- A larger joint constant is available on exactly the same chosen blocks,
with the same uniform error term and the same sequence tending to zero. -/
theorem pricedVarianceBlockBound_mono {h h' : ℝ} (hh : h ≤ h')
    (hb : PricedVarianceBlockBound U g K h) : PricedVarianceBlockBound U g K h' := by
  let P := transferSingletonBounds U g (blockRefinement_middle Native) K
  obtain ⟨u,hu,c,hc,ht⟩ := hb
  refine ⟨u,hu,c,hc,?_⟩
  filter_upwards [ht] with L hL
  intro C hC hi B hB hY
  exact (hL C hC hi B hB hY).trans (add_le_add (mul_le_mul_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 64)) le_rfl)
    (Param.counterexample_pos params (Y := (productionData P).Y) hC (L := L) (A := B) hY).le) le_rfl)

/-- The original exact allocation, or the numerical spectral allocation
with the additional allowance, suffices for the increased exact allocation. -/
theorem pricedVarianceBlockBound_allowance {h : ℝ} (r : TiltedPrimeRows)
    (hb : PricedVarianceBlockBound U g K h ∨ SpectralVarianceBlockBound U g K (h+jointAllowance)) :
    PricedVarianceBlockBound U g K (h+jointAllowance) := by
  rcases hb with hb|hb
  · exact pricedVarianceBlockBound_mono U g K (le_add_of_nonneg_right (by norm_num [jointAllowance])) hb
  · exact pricedVarianceBlockBound_of_spectral U g K r hb

end Sarkozy.RecordInduction.Selected.Repair
