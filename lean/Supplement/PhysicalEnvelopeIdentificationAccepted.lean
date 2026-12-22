module

public import Supplement.PhysicalEnvelopeIdentificationVerifiedTail

/-! The accepted part of the twelve-query comparison law at a physical tail prime,
with the mass removed by the five degrees of the deletion polynomial. -/
@[expose] public section

namespace Sarkozy.RecordInduction.TailIdentification

open Finset Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.PartVRecords Sarkozy.UpperComparison
  Sarkozy.TailPrices Sarkozy.Mixing Sarkozy.RecordExpansion Sarkozy.TheoremC

private theorem paper_root_kept : paperFate UpperComparison.rootIdx = .kept := by decide +kernel

private theorem retained_root (r : ℝ) : retained r UpperComparison.rootIdx = 1 := by
  unfold retained
  rw [ite_eq_right (by rw [paper_root_kept]; decide)]
  simp [upCoeff, UpperComparison.rootIdx, PType.deg, tailWeights.w_LL]

noncomputable def nonrootMass (r : ℝ) : ℝ := ∑ i ∈ univ.erase UpperComparison.rootIdx, retained r i

private theorem root_add_nonroot (r : ℝ) : 1 + nonrootMass r = ∑ i, retained r i := by
  simpa only [retained_root, nonrootMass] using
    add_sum_erase univ (retained r) (mem_univ UpperComparison.rootIdx)

theorem nonrootMass_pos (p : ℕ) [Fact p.Prime] : 0 < nonrootMass (tailR p) := by
  have hld : paperFate ldIdx = .kept := by decide +kernel
  have he : retained (tailR p) ldIdx = TailPrices.tailC p ldIdx := by
    simp [retained, hld, TailPrices.tailC, retainedCoeff, ld_kept]
  exact ((tailC_ld_pos (p := p)).trans_eq he.symm).trans_le
    (single_le_sum (f := retained (tailR p)) (fun i _ => retained_nonneg (tailR_nonneg p) i)
      (mem_erase.mpr ⟨ld_ne_root, mem_univ _⟩))

theorem nonrootMass_le (p : ℕ) : nonrootMass (tailR p) ≤ tailH p := by
  have h := (root_add_nonroot (tailR p)).trans (retained_sum _)
  have hd : 0 ≤ piDel (tailR p) := by
    rw [← deletion_polynomial]
    exact sum_nonneg fun i _ => upCoeff_nonneg _ (tailR_nonneg p) i
  unfold tailH
  linarith only [h, hd]

/-- Mass of the accepted subprobability relative to the original reference normalizer. -/
noncomputable def acceptedMass (p : ℕ) : ℝ :=
  (upPoly tailWeights (tailR p) - piDel (tailR p)) / upPoly tailWeights (tailR p)

theorem acceptedMass_pos (p : ℕ) : 0 < acceptedMass p := by
  unfold acceptedMass
  rw [← retained_sum]
  exact div_pos (retained_pos (tailR_nonneg p)) (one_pos.trans_le (one_le_upPoly _ (tailR_nonneg p)))

variable {p : ℕ} [Fact p.Prime] (w : Target.Weil) (h4 : P4 ≤ p)

local notation "component" => selectedComponent (ComparisonLawPaper.tailNe w h4) (physicalReplacements w h4)
local notation "r" => tailR p

private theorem corrected_root : component UpperComparison.rootIdx =
    tailRootComponent p (ComparisonLawPaper.tailNe w h4) := by
  unfold selectedComponent
  rw [dite_eq_right (by rw [paper_root_kept]; decide)]
  rfl

/-- Root and nonroot decomposition of the corrected twelve-query law, with the six
original query-pair marginals obtained by restricting the twelve proved marginals. -/
noncomputable def physical_accepted :
    AcceptedTailData p (ComparisonLawPaper.tailNe w h4) (correctedTwelveLaw w h4) where
  h' := nonrootMass r
  ρt z := ∑ i ∈ univ.erase UpperComparison.rootIdx, retained r i * (component i).weight z
  ρt_nonneg z := sum_nonneg fun i _ => mul_nonneg (retained_nonneg (tailR_nonneg p) i) ((component i).nonneg z)
  ρt_mass := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => by rw [← mul_sum, (component i).total, mul_one]
  h'_pos := nonrootMass_pos p
  h'_le := nonrootMass_le p
  decomp z := by
    change (∑ i, retained r i / (∑ j, retained r j) * (component i).weight z) = _
    have h : (∑ i, retained r i / (∑ j, retained r j) * (component i).weight z) =
        (∑ i, retained r i * (component i).weight z) / (∑ j, retained r j) := by
      rw [sum_div]
      exact sum_congr rfl fun i _ => by ring
    rw [h, root_add_nonroot]
    congr 1
    rw [← add_sum_erase univ (fun i => retained r i * (component i).weight z)
      (mem_univ UpperComparison.rootIdx), retained_root, one_mul, corrected_root]
  uniform := (physical_corrected_marginals w h4).2.1
  pair j x y := (physical_corrected_marginals w h4).2.2 false j x y

/-- The root and nonroot mass in the accepted record recover the original normalizer
after subtraction of the manuscript's deleted mass. -/
theorem physical_accepted_normalizer :
    1 + (physical_accepted w h4).h' = upPoly tailWeights r - piDel r :=
  (root_add_nonroot r).trans (retained_sum r)

/-- The normalized accepted law, multiplied by its subprobability mass, is the sum
of the retained and repaired records at the original reference normalizer. -/
theorem physical_accepted_smul :
    acceptedMass p • signedIntegral (correctedTwelveLaw w h4).weight =
      ∑ i, (retained r i / upPoly tailWeights r) • signedIntegral (component i).weight := by
  have hpos := (retained_pos (tailR_nonneg p)).ne'
  have hP := (one_pos.trans_le (one_le_upPoly tailWeights (tailR_nonneg p))).ne'
  apply LinearMap.ext
  intro f
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]
  change acceptedMass p * (FiniteLaw.mixture _ component).expect f =
    ∑ i, (retained r i / upPoly tailWeights r) * (component i).expect f
  rw [FiniteLaw.expect_mixture]
  change acceptedMass p * (∑ i, retained r i / (∑ j, retained r j) * (component i).expect f) = _
  rw [acceptedMass, ← retained_sum, mul_sum]
  exact sum_congr rfl fun i _ => by field_simp [hpos, hP]

end Sarkozy.RecordInduction.TailIdentification
