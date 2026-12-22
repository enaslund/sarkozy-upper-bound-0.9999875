module

public import Supplement.SelectedStarPhysical
public import Supplement.PhysicalSelectedSkewStar

/-! The signed fold comparison holds at the recorded prices for every selected middle piece. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle

open Sarkozy.PrimeGram Sarkozy.Labellings Sarkozy.PartV Sarkozy.MainFinal2 Sarkozy.SignedComponents
  Sarkozy.BlockSpecPaper Sarkozy.MainAnchor Sarkozy.FirstStagePaper Sarkozy.NormBoundsPaper4 Sarkozy.PartVLaws

set_option maxHeartbeats 0 in
theorem leadingReserve : ∀ k : Fin 33, 0 ≤ value (rows k).foldLead ∧
    1+(127/500:ℚ)^2+(1-127/500:ℚ)^2 ≤ (value (rows k).foldLead)^2 := by decide +kernel

theorem leadingStarForms : LeadingStarForms := by
  intro b k _ hne j f g _ _
  let pr := primes b
  let p := pr j
  have hp : 2^24 ≤ p := SignedEstimates.blockPrime_ge b j
  have h3 (l) : pr l%4=3 := (blockPrimes_mod_ge b l).1
  have h19 (l) : 19 ≤ pr l := (by decide : 19 ≤ 2^24).trans (SignedEstimates.blockPrime_ge b l)
  obtain ⟨hR,h3',_⟩ := primeHyps h3 h19 j
  have hp' : 2^24 ≤ Fintype.card (ZMod p) := by rw [ZMod.card]; exact hp
  have h := VerifiedFold.Leading.physical_bound (hne.F2 j) hR h3' hp' f g
  rw [ZMod.card,Real.sqrt_inv] at h
  have hrow := leadingReserve k
  have h0 := (Rat.cast_le (K:=ℝ)).mpr hrow.1
  have h2 := (Rat.cast_le (K:=ℝ)).mpr hrow.2
  push_cast at h0 h2
  have hL : VerifiedFold.Leading.leadingConst ≤ (prices k).ℓ :=
    (Real.sqrt_le_iff).mpr ⟨h0,h2⟩
  change |E2 _ f g| ≤ ((prices k).ℓ*rP pr j+1/100*(p:ℝ)⁻¹)*_
  exact h.trans (mul_le_mul_of_nonneg_right
    (add_le_add_left (mul_le_mul_of_nonneg_right hL (by positivity : 0 ≤ (√(p:ℝ))⁻¹)) _)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))

theorem comparisonFolds (w : Target.Weil) (A : LocalInputs) : ComparisonFoldBounds w A :=
  comparisonFolds_of_leading w A leadingStarForms

end Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle
