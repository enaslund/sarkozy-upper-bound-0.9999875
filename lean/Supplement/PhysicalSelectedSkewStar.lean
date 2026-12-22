module

public import Supplement.PhysicalSelectedSymmetricFold
public import Supplement.SelectedSignedSkewForm

/-! The selected middle comparison from the three-arm leading kernel alone,
with every other skew term accounted for on the physical laws. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle

open Finset Matrix Sarkozy.PrimeGram Sarkozy.SignedGram Sarkozy.SignedComponents Sarkozy.SignedDecomp
  Sarkozy.SignedEstimates Sarkozy.Labellings Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.MiddleComparison
  Sarkozy.BlockSpecPaper Sarkozy.CancellationSteps Sarkozy.FirstStagePaper Sarkozy.MainFinal2
  Sarkozy.MainAnchor Sarkozy.NormBoundsPaper4 Sarkozy.SignedDecompCrude Sarkozy.FoldSymSkew

set_option maxHeartbeats 0 in
theorem skewReserve : ∀ k : Fin 33, (474/100:ℚ) ≤ value (rows k).foldRem := by decide +kernel

/-- A bound on the explicit unrepaired leading star, on the physical centered functions. -/
def LeadingStarForms : Prop :=
  ∀ b k, blockSite b = .inl k → ∀ (hne : MiddleNonempty (primes b)) j
    (f g : Ai (primes b) j → ℝ), mP hne j ⬝ᵥ f=0 → mP hne j ⬝ᵥ g=0 →
    |E2 (MiddleRecords.Lt tPaper) f g| ≤
      ((prices k).ℓ*rP (primes b) j+1/100*(primes b j:ℝ)⁻¹)*
        (√(mip (mP hne j) f f)*√(mip (mP hne j) g g))

theorem skew_of_leading (w : Target.Weil) (hstar : LeadingStarForms) : SkewComparisonPrimeForms w := by
  intro b k hs hne j
  let pr := primes b
  let p := pr j
  have hp : 2^24 ≤ p := SignedEstimates.blockPrime_ge b j
  have h3 (l) : pr l%4=3 := (blockPrimes_mod_ge b l).1
  have h19 (l) : 19 ≤ pr l := (by decide : 19 ≤ 2^24).trans (SignedEstimates.blockPrime_ge b l)
  obtain ⟨hR,h3',_⟩ := primeHyps h3 h19 j
  have hp' : 2^24 ≤ Fintype.card (ZMod p) := by rw [ZMod.card]; exact hp
  have hrec := recordForm_mono (record_form w hne j) (VerifiedFold.normalization_price hp)
  intro f g hf hg
  have h := VerifiedFold.Skew.of_star (hne.F2 j) hR h3' hp' _ hrec f g hf hg (hstar b k hs hne j f g hf hg)
  rw [ZMod.card,dot_sum_smul,dot_sum_smul] at h
  let N := √(mip (mP hne j) f f)*√(mip (mP hne j) g g)
  have hn : 0 ≤ N := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hq : (p:ℝ)⁻¹ = rP pr j^2 := by rw [rP,inv_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  have hg' := (Rat.cast_le (K := ℝ)).mpr (skewReserve k)
  push_cast at hg'
  have ha : (474/100:ℝ) ≤ (prices k).aF := hg'
  let s := (prices k).ℓ*rP pr j
  change _ ≤ (s+1/100*(p:ℝ)⁻¹+473/100*(p:ℝ)⁻¹)*N at h
  rw [hq] at h
  have hh := h.trans (mul_le_mul_of_nonneg_right
    (show s+1/100*rP pr j^2+473/100*rP pr j^2 ≤ s+(prices k).aF*rP pr j^2 by
      linarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg (rP pr j))]) hn)
  unfold mixChg1
  rw [split_half,←mip_eq_sq,←mip_eq_sq]
  dsimp only [s,N,pr] at hh
  convert hh using 1 <;> ring_nf

theorem comparisonFolds_of_leading (w : Target.Weil) (A : LocalInputs) (h : LeadingStarForms) :
    ComparisonFoldBounds w A := comparisonFolds_of_skew w A (skew_of_leading w h)

end Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle
