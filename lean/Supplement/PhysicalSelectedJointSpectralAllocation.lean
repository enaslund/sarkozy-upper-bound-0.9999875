module

public import Supplement.PhysicalSelectedJointPricedVariance
public import Supplement.PhysicalSelectedJointSpectralFold

/-! The single remaining signed allocation after all four local mean arms on
all 33 pieces have explicit root-to-fold chi-square coefficients. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair

open Finset Sarkozy.TheoremC Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.BlockFrame Sarkozy.BlockSpecPaper
  Sarkozy.RecordInduction.Production Sarkozy.RecordInduction.BlockClosing Sarkozy.MainAnchor Sarkozy.MainTarget
  Sarkozy.FirstStagePaper Sarkozy.EnvelopeEnergiesPaper Sarkozy.SignedComponents ChosenMiddle

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A) (g : FoldGrams hW A)
local notation "Native" => signedMiddleRefinements (hMR := hMR) (hFour := hFour) U (sideInputs hW A g)
variable {d : LedgerInputs.Channel → ℝ} (H : ComplementBounds (prefixOnly (refinementOfMiddle
  (U.toPrefix (hMR := hMR) (hFour := hFour) prices)
  (signedMiddleRefinements (hMR := hMR) (hFour := hFour) U (sideInputs hW A g)))) d)

/-- Both orientations can spend the same chi-square or uniform range price.
The common multiplier is the sum of their actual filled matching weights. -/
noncomputable def spectralMatchingPrice (L : ℕ) (B : Finset ℤ) (b : Blk) (i : Fin 33) : ℝ :=
  let hn := blockNonempty hW b
  (∑ j,matchingFoldWeight hW b i hn j)*spectralFoldPrice U H L B b i -
    filledMatchingCharge hW b i hn*foldOrbitMain U H L B b

private theorem spectralMatchingPrice_le (L : ℕ) (B : Finset ℤ) {b : Blk} {i : Fin 33}
    (hs : blockSite b=.inl i) (roots : TiltedPrimeRows) :
    spectralMatchingPrice U g H L B b i ≤ matchingFoldPrice U H L B b i := by
  unfold spectralMatchingPrice matchingFoldPrice
  apply sub_le_sub_right
  rw [sum_mul]
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (spectralFoldPrice_le U H hs roots L B j)
    (matchingFoldWeight_nonneg ..)

noncomputable def spectralMatchingSingleton (left : Bool) (L : ℕ) (B : Finset ℤ) : ScaleAtom L → ℝ
  | .inl (.inr b) =>
    let a : ScaleAtom L := .inl (.inr b)
    match blockSite b with
    | .inl i => spectralMatchingPrice U g H L B b i
    | .inr _ => singletonRecovered U g H left L B a
  | .inl (.inl q) => singletonRecovered U g H left L B (.inl (.inl q))
  | .inr j => singletonRecovered U g H left L B (.inr j)

noncomputable def spectralMatchingCredit (left : Bool) (L : ℕ) (B : Finset ℤ) : ℝ :=
  (∑ a,spectralMatchingSingleton U g H left L B a)+retainedMultiCredit H left L B

/-- The lookup on the selected lifted sites has the same raw law for every
other retained support. The rounded numerical means are lower credits in the
original allocation under its existing tilted chamber input. -/
theorem spectralMatchingCredit_le (roots : TiltedPrimeRows) (left : Bool) (L : ℕ) (B : Finset ℤ) :
    spectralMatchingCredit U g H left L B ≤ matchingMeanCredit U g H left L B := by
  unfold spectralMatchingCredit matchingMeanCredit
  apply add_le_add _ le_rfl
  apply sum_le_sum
  rintro ((q|b)|j) _
  · rfl
  · cases hs : blockSite b with
    | inl i => simpa only [spectralMatchingSingleton,matchingSingleton,hs] using spectralMatchingPrice_le U g H L B hs roots
    | inr i => simp only [spectralMatchingSingleton,matchingSingleton,hs,le_rfl]
  · rfl

variable (K : ComplementBounds (prefixOnly (blockRefinement (refinementOfMiddle
  (U.toPrefix (hMR := hMR) (hFour := hFour) prices)
  (signedMiddleRefinements (hMR := hMR) (hFour := hFour) U (sideInputs hW A g))))) d)

/-- The full allocation with numerical root marginal coefficients on every
middle singleton and the physical word-by-word variance prices. -/
def SpectralVarianceBlockBound (h : ℝ) : Prop :=
  let P := transferSingletonBounds U g (blockRefinement_middle Native) K
  PricedVarianceAllocation U P (spectralMatchingCredit U g P) h

private theorem reduce_mean {x a b c d y : ℝ} (hac : a≤c) (hbd : b≤d) :
    x-(c+d)/2+y ≤ x-(a+b)/2+y := by linarith only [hac,hbd]

theorem pricedVarianceBlockBound_of_spectral (roots : TiltedPrimeRows) {h : ℝ}
    (hb : SpectralVarianceBlockBound U g K h) : PricedVarianceBlockBound U g K h := by
  let P := transferSingletonBounds U g (blockRefinement_middle Native) K
  obtain ⟨u,hu,c,hc,ht⟩ := hb
  refine ⟨u,hu,c,hc,?_⟩
  filter_upwards [ht] with L hL
  intro C hC hi B hB hY
  exact (reduce_mean (spectralMatchingCredit_le U g P roots true L B)
    (spectralMatchingCredit_le U g P roots false L B)).trans (hL C hC hi B hB hY)

end Sarkozy.RecordInduction.Selected.Repair
