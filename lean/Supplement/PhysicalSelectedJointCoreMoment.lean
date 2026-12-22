module

public import Supplement.PhysicalProductionMiddleFrame

/-! The four added middle diagonal records on either matching side have a unit
mixed moment for arbitrary nonnegative coefficients. Only their own mass is
needed when passing from the signed Gram background to the positive mean. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair

open Finset Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.PartVRecords Sarkozy.Labellings Sarkozy.TheoremC
  Sarkozy.UpperComparison Sarkozy.Comparison Sarkozy.Structured Sarkozy.RecordExpansion
  Sarkozy.EnvelopeEnergiesPaper Sarkozy.MiddleComparison Sarkozy.SignedComponents
  Sarkozy.BlockFrame Sarkozy.BlockSpecPaper Sarkozy.FirstStagePaper Sarkozy.DensityUpgrade
  Sarkozy.MiddleRecords Sarkozy.CancellationSteps Sarkozy.MainAnchor Sarkozy.MiddleRefinement
  Sarkozy.RecordInduction.Production Sarkozy.BlockAnchor Sarkozy.MainTarget

private def sideIndex : SideIdx → MidIdx
  | .inl j => (false,⟨.D,foldPat j⟩)
  | .inr j => (true,⟨.S,j⟩)

/-- Uniform unit moment of the exact two fold companions and two matching diagonals.
Arbitrary nonnegative coefficients allow deleting any orientation. -/
theorem physical_middle_core_moment (b : Blk) (hne : MiddleNonempty (primes b))
    (root : FiniteLaw (ZMod 6 × Fin 2 → PartV.BlockLabel (primes b)))
    (W : MiddleWeights) (I : MiddleInputs) {r : ℝ} (hr : 0 ≤ r)
    (c : SideIdx → ℝ) (hc : ∀ j, 0 ≤ c j) :
    let F := middleFrame (primes b) hne root W I hr (firstInputs.bmin b) (classThree_blockPrimes b)
    let K := ∑ j,c j • sideRec F j
    ∀ hv : 0 < totalVariation (lawDensity K), MixedLpBound (variationLaw _ hv) (72/params.densityExponent) 1 := by
  intro F K hv
  let μ := fun j => middleDiagonal F.F (sideIndex j)
  have hmeas (j) : sideRec F j = signedIntegral (μ j).weight := by
    cases j with
    | inl j => rfl
    | inr j => exact middle_diagonal_eq _ _
  have hm : K = tildeMeasure c μ := by
    change (∑ j,c j • sideRec F j) = ∑ j,c j • signedIntegral (μ j).weight
    simp only [hmeas]
  obtain ⟨ht,he⟩ := variation_eq_weightedCompletion K c hc μ hm hv
  rw [he]
  have h64 (j) : 64 ≤ primes b j :=
    (show 64 ≤ Q3 by decide).trans (blockPrimes_mod_ge b j).2
  have hsite (j) : MixedLpBound (μ j) (72/params.densityExponent) 1 := by
    have hL : (sideIndex j).2.1 ≠ .L := by cases j <;> simp [sideIndex]
    have hC : (sideIndex j).2.1 ≠ .C := by cases j <;> simp [sideIndex]
    have hh := middle_diagonal_L66 (primes b) hne root h64 (sideIndex j) hL hC
    exact hh.mono_exponent zero_le_one (by norm_num) (by norm_num [params,blockGateTheta])
  have h := mixedLpBound_mixture (normWeights c hc ht) μ (72/params.densityExponent) (fun _ => 1) hsite
  rw [FiniteLaw.expect_const] at h
  exact h

end Sarkozy.RecordInduction.Selected.Repair
