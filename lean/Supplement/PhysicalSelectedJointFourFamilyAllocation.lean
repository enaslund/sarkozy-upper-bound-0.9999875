module

public import Supplement.PhysicalSelectedJointMeanBooking
public import Supplement.PhysicalSelectedJointExteriorAllocation

/-! The singly exterior variance allocation using the four explicit
multisite mean families and either matching singleton price. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair

open Finset Sarkozy.TheoremC Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor
  Sarkozy.MainAnchor Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.PartV Sarkozy.BlockSpecPaper
  Sarkozy.RecordInduction.BlockClosing Sarkozy.RecordInduction.Production Sarkozy.Structured Sarkozy.Comparison
  Sarkozy.FirstStagePaper Sarkozy.TheoremCBlock Sarkozy.PartVRecords ChosenMiddle

set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 1024
set_option maxRecDepth 8192

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A) (g : FoldGrams hW A) {d : LedgerInputs.Channel → ℝ}
local notation "Native" => signedMiddleRefinements (hMR := hMR) (hFour := hFour) U (sideInputs hW A g)
variable (H : ComplementBounds (prefixOnly (refinementOfMiddle (U.toPrefix (hMR := hMR) (hFour := hFour) prices)
  (signedMiddleRefinements (hMR := hMR) (hFour := hFour) U (sideInputs hW A g)))) d)

noncomputable def fourFamilyMeanCredit (spectral left : Bool) (L : ℕ) (B : Finset ℤ) :=
  (if spectral then ∑ a,spectralMatchingSingleton U g H left L B a else ∑ a,matchingSingleton U g H left L B a)+
    fourFamilyMultiCredit U g H left L B

theorem fourFamilyMeanCredit_le (spectral left : Bool) (L : ℕ) (B : Finset ℤ) :
    fourFamilyMeanCredit U g H spectral left L B ≤
      (if spectral then spectralMatchingCredit U g H else matchingMeanCredit U g H) left L B := by
  have h := fourFamilyMultiCredit_le U g H left L B
  cases spectral with
  | false =>
    simp only [fourFamilyMeanCredit,Bool.false_eq_true,ite_false,matchingMeanCredit]
    exact add_le_add_right h _
  | true =>
    simp only [fourFamilyMeanCredit,ite_true,spectralMatchingCredit]
    exact add_le_add_right h _

variable (K : ComplementBounds (prefixOnly (blockRefinement (refinementOfMiddle
  (U.toPrefix (hMR := hMR) (hFour := hFour) prices) (signedMiddleRefinements (hMR := hMR) (hFour := hFour) U (sideInputs hW A g))))) d)

/-- The physical block allocation with the mean evaluated on disjoint
polarized pairs, nonempty matching, odd-fold and even-fold assignments. -/
def FourFamilyExteriorBlockBound (spectral : Bool) (h : ℝ) : Prop :=
  let P := transferSingletonBounds U g (blockRefinement_middle Native) K
  VarianceAllocationWithLoss U P (singletonExteriorLoss U P) (fourFamilyMeanCredit U g P spectral) h

theorem singletonExteriorBlockBound_of_fourFamilies {spectral : Bool} {h : ℝ}
    (hb : FourFamilyExteriorBlockBound U g K spectral h) : SingletonExteriorBlockBound U g K spectral h := by
  let P := transferSingletonBounds U g (blockRefinement_middle Native) K
  obtain ⟨u,hu,c,hc,ht⟩ := hb
  refine ⟨u,hu,c,hc,?_⟩
  filter_upwards [ht] with L hL
  intro C hC hi B hB hY
  have h₀ := hL C hC hi B hB hY
  have h₁ := fourFamilyMeanCredit_le U g P spectral true L B
  have h₂ := fourFamilyMeanCredit_le U g P spectral false L B
  change 63*singletonExteriorLoss U P L B-(_+_)/2+_ ≤ _
  linarith only [h₀,h₁,h₂]

end Sarkozy.RecordInduction.Selected.Repair
