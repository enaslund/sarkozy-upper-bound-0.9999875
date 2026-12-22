module

public import Supplement.PhysicalProductionDiagonals
public import Sarkozy.Moments.CoarseDeficit
public import Sarkozy.EnvelopeInputs.SharpTensorBound

/-! The symmetric, skew and combined tail envelopes at the upgraded density exponent. -/
@[expose] public section

namespace Sarkozy.RecordInduction.Production

open Finset Sarkozy.PartV Sarkozy.Labellings Sarkozy.TheoremC
  Sarkozy.UpperComparison Sarkozy.RecordExpansion Sarkozy.Comparison
  Sarkozy.TailPrices Sarkozy.ComparisonLawPaper Sarkozy.RecordInduction.TailIdentification

/-- The two upper pattern states outside the repeated-pair certificate. -/
def exceptionalPatterns : Finset UpIdx :=
  univ.filter fun i => i.2.1 = (.C,.C) ∨ i.2.1 = (.L,.L)

/-- Patterns satisfying the repeated-pair certificate. -/
def ordinaryPatterns : Finset UpIdx := univ \ exceptionalPatterns

private def constantRecords := univ.filter fun i : UpIdx => i.2.1 = (.C,.C)

private theorem exceptional_schedule : ∀ i : UpIdx,
    (i.2.1 = (.L,.L) → paperFate i = .kept) ∧
    (i.2.1 = (.C,.C) → paperFate i = .deleted ∧ 6 ≤ upperDeg i) := by decide +kernel

private theorem constant_weight : (∑ i ∈ constantRecords, tailWQ i) ≤ 2^100 := by decide +kernel

private theorem ordinary_witness : extra false false ∈ ordinaryPatterns ∧
    paperFate (extra false false) = .deleted ∧ upperDeg (extra false false) = 3 ∧
    1 ≤ tailWQ (extra false false) := by decide +kernel

/-- The scalar deficit cost of a constant-label record at the endpoint 51/50. -/
theorem constant_pattern_cost (p : ℕ) :
    typedCost 70 (1200/17) 72 72 p ≤ 256 * (p : ℝ)^(1/50:ℝ) := by
  have hs : 1 ≤ (240/119 : ℝ) := by norm_num
  have hT : 1 ≤ (240/119 : ℝ) ^ (120 : ℝ) := Real.one_le_rpow hs (by norm_num)
  have hc : coarseGapConstant (119/120) (51/50) ≤ 256 := by
    unfold coarseGapConstant
    rw [show 2 / (119/120:ℝ) = 240/119 by norm_num,
      show 1 / (1 - 119/120:ℝ) = 120 by norm_num]
    rw [max_eq_right hT, ← Real.rpow_mul (by norm_num)]
    norm_num1
    apply max_le _ (by norm_num)
    have hbase := Real.rpow_le_rpow (by norm_num : 0 ≤ (240/119:ℝ)) (by norm_num : (240/119:ℝ) ≤ 3) (by norm_num : (0:ℝ) ≤ 17/5)
    have hexp := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3) (by norm_num : (17/5:ℝ) ≤ 4)
    norm_num at hexp
    nlinarith only [hbase,hexp]
  unfold typedCost
  norm_num1
  rw [one_mul]
  exact mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg (Nat.cast_nonneg _) _)

variable {p : ℕ} [Fact p.Prime] (w : Target.Weil) (h4 : P4 ≤ p)

local notation "r" => tailR p
local notation "P" => upPoly tailWeights (tailR p)
local notation "π" => atomRecordPrice w h4

private theorem exceptional_price (e : ChangeType) :
    ∑ i ∈ exceptionalPatterns, π i e =
      (if e = .sym then (∑ i ∈ constantRecords, upCoeff tailWeights r i) / P else 0) := by
  have hequal : ∀ i ∈ exceptionalPatterns, π i e =
      (if e = .sym ∧ i ∈ constantRecords then upCoeff tailWeights r i / P else 0) := by
    intro i hi
    rcases (mem_filter.mp hi).2 with hC | hL
    · have hd := ((exceptional_schedule i).2 hC).1
      have hm : i ∈ constantRecords := mem_filter.mpr ⟨mem_univ _,hC⟩
      simp [atomRecordPrice,repairNumerator,hd,hm,ite_div]
    · have hk := (exceptional_schedule i).1 hL
      have hm : i ∉ constantRecords := by simp [constantRecords,hL]
      simp [atomRecordPrice,repairNumerator,hk,hm]
  rw [sum_congr rfl hequal]
  cases e
  · simp only [true_and,↓reduceIte]
    rw [← sum_filter, ← sum_div]
    have hh : exceptionalPatterns.filter (fun i => i ∈ constantRecords) = constantRecords := by
      ext i
      simp [exceptionalPatterns,constantRecords]
      exact Or.inl
    rw [hh]
  · simp

omit [Fact p.Prime] in
private theorem constant_mass_bound (h4 : P4 ≤ p) :
    ∑ i ∈ constantRecords, upCoeff tailWeights r i ≤ 2^100 * r^6 := by
  have hr0 := tailR_nonneg p
  have hr1 : r ≤ 1 := (TailPrices.tailR_le h4).trans (by norm_num)
  calc ∑ i ∈ constantRecords, upCoeff tailWeights r i ≤ ∑ i ∈ constantRecords, (tailWQ i : ℝ)*r^6 := by
         refine sum_le_sum fun i hi => ?_
         rw [upCoeff_tail]
         apply mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0 hr1 ((exceptional_schedule i).2 (mem_filter.mp hi).2).2)
         exact_mod_cast (show 0 ≤ tailWQ i from by
           have h : ∀ j : UpIdx, 0 ≤ tailWQ j := by decide +kernel
           exact h i)
       _ ≤ _ := by
         rw [← sum_mul]
         apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr0 _)
         exact_mod_cast constant_weight

private theorem ordinary_price :
    r^3 / P ≤ ∑ i ∈ ordinaryPatterns, π i .sym := by
  obtain ⟨hi,hd,hdeg,hc⟩ := ordinary_witness
  apply le_trans _ (single_le_sum (fun i _ => recordPrice_nonneg w h4 i .sym) hi)
  simp only [atomRecordPrice,repairNumerator,hd,reduceCtorEq,↓reduceDIte,↓reduceIte,true_and,zero_add]
  refine div_le_div_of_nonneg_right ?_ (zero_le_one.trans (one_le_upPoly _ (tailR_nonneg p)))
  rw [upCoeff_tail,hdeg]
  exact le_mul_of_one_le_left (pow_nonneg (tailR_nonneg p) _) (by exact_mod_cast hc)

/-- The constant-label exceptional part is paid by ordinary physical
record mass under the scalar deficit inequality at density endpoint 51/50. -/
private theorem tail_packet_balance (e : ChangeType) :
    (∑ i ∈ exceptionalPatterns, π i e) * typedCost 70 (1200/17) 72 72 p ≤ ∑ i ∈ ordinaryPatterns, π i e := by
  have hp0 : 0 < p := Nat.Prime.pos Fact.out
  have hr0 := tailR_nonneg p
  have hP := zero_le_one.trans (one_le_upPoly tailWeights hr0)
  rw [exceptional_price]
  cases e
  · simp only [↓reduceIte]
    apply le_trans _ (ordinary_price w h4)
    have hcost0 : 0 ≤ typedCost 70 (1200/17) 72 72 p := by
      unfold typedCost
      positivity [coarseGapConstant_pos (by norm_num : (0:ℝ) < 70/(1200/17)) (ℓ := (72:ℝ)/(1200/17))]
    have hw : (p:ℝ)^(1/50:ℝ) ≤ p := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp0 : (1:ℝ) ≤ p) (by norm_num : (1/50:ℝ) ≤ 1)
    have hcost := (constant_pattern_cost p).trans (mul_le_mul_of_nonneg_left hw (by norm_num))
    have hx := mul_le_mul (constant_mass_bound h4) hcost hcost0
      (mul_nonneg (by positivity) (pow_nonneg hr0 6))
    have hsqp : r^2 * p = 1 := by
      rw [PartV.tailR_eq]
      field_simp [Real.sq_sqrt (Nat.cast_nonneg p), (by exact_mod_cast hp0.ne' : (p:ℝ) ≠ 0)]
      exact (Real.sq_sqrt (Nat.cast_nonneg p)).symm
    have ht : (2:ℝ)^100 * 256 * r ≤ 1 := by
      have h := mul_le_mul_of_nonneg_left (TailPrices.tailR_le h4) (by positivity : 0 ≤ (2:ℝ)^100 * 256)
      norm_num at h ⊢
      linarith only [h]
    have htop : (2:ℝ)^100*r^6*(256*p) ≤ r^3 := by
      calc (2:ℝ)^100*r^6*(256*p) = ((2:ℝ)^100*256*r)*r^3*(r^2*p) := by ring
           _ ≤ r^3 := by rw [hsqp,mul_one]; exact mul_le_of_le_one_left (pow_nonneg hr0 _) ht
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hx.trans htop) hP
  · simp only [reduceCtorEq,↓reduceIte,zero_mul]
    exact sum_nonneg fun i _ => recordPrice_nonneg w h4 i .skew

/-- The 72-slot mixed-moment criterion for the actual indexed upper and
tail envelopes. The single scalar comparison uses their assigned masses. -/
theorem record_packet_moment {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    (μ : UpIdx → FiniteLaw (Slot → X)) (hu : ∀ i, HasUniformMarginals (μ i))
    (hm : ∀ i : UpIdx, i.2.1 ≠ (.L,.L) → i.2.1 ≠ (.C,.C) → MixedLpBound (μ i) 70 1)
    (c : UpIdx → ℝ) (hc : ∀ i, 0 ≤ c i) (hpos : 0 < ∑ i, c i)
    (hbal : (∑ i ∈ exceptionalPatterns, c i) * typedCost 70 (1200/17) 72 72 (Fintype.card X) ≤
      ∑ i ∈ ordinaryPatterns, c i) : MixedLpBound (weightedCompletion c hc hpos μ) (1200/17) 1 := by
  let q (i : UpIdx) : ℝ := if i ∈ exceptionalPatterns then 72 else 70
  have hq (i : UpIdx) : 0 < q i := by simp only [q]; split_ifs <;> norm_num
  have hl (i : UpIdx) : MixedLpBound (μ i) (q i) 1 := by
    dsimp only [q]
    split_ifs with h
    · simpa only [card_slot,Nat.cast_ofNat] using
        mixedLpBound_of_uniform_marginals _ (hu i)
    · have hd : i.2.1 ≠ (.C,.C) ∧ i.2.1 ≠ (.L,.L) := by simpa [exceptionalPatterns] using h
      exact hm i hd.2 hd.1
  apply mixedLpBound_typed_mixture_coarse _ _ q (s := 70) (by norm_num) (by norm_num) hq
    (fun i => by rw [card_slot]; dsimp only [q]; split_ifs <;> norm_num) hl
  have he : univ.filter (fun i => (1200/17:ℝ) < q i) = exceptionalPatterns := by
    ext i
    by_cases h : i ∈ exceptionalPatterns <;> simp [q,h] <;> norm_num
  have ho : univ.filter (fun i => q i ≤ 70) = ordinaryPatterns := by
    ext i
    by_cases h : i ∈ exceptionalPatterns <;> norm_num [q,h,ordinaryPatterns]
  rw [he,ho,card_slot]
  simp only [normWeights]
  have hqe (i : UpIdx) (hi : i ∈ exceptionalPatterns) : q i = 72 := ite_eq_left hi
  rw [sum_congr rfl (fun i hi => by rw [hqe i hi]), ← sum_mul, ← sum_div, ← sum_div, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hbal hpos.le

private theorem moment_of_balance (c : UpIdx → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hpos : 0 < ∑ i, c i) (hbal : (∑ i ∈ exceptionalPatterns, c i) * typedCost 70 (1200/17) 72 72 p ≤ ∑ i ∈ ordinaryPatterns, c i) :
    MixedLpBound (weightedCompletion c hc hpos (diagonalLaw (tailNe w h4))) (1200/17) 1 := by
  have h64 : (64:ℝ) ≤ p := le_trans (by norm_num : (64:ℝ) ≤ 2^20)
    (PartVLaws.two_pow_20_le_P4.trans (by exact_mod_cast h4))
  apply record_packet_moment _ (diagonalLaw_uniform _) (diagonalLaw_L70 _ (by exact_mod_cast h64))
  rwa [ZMod.card]

/-- The normalized positive envelope of either channel of the twelve-query
tail atom has unit mixed moment at the stronger density endpoint 51/50. -/
theorem tail_packet_moment (e : ChangeType) (hpos : 0 < ∑ i, π i e) :
    MixedLpBound (weightedCompletion (fun i => π i e) (fun i => recordPrice_nonneg w h4 i e) hpos
      (diagonalLaw (tailNe w h4))) (1200/17) 1 :=
  moment_of_balance w h4 _ _ hpos (tail_packet_balance w h4 e)

/-- The actual combined CP4 increment on the selected 392-record tail atom. -/
noncomputable def tailIncrement : SlotMeasure (ZMod p) :=
  ∑ i, (π i .sym • tailEnv p (tailNe w h4) i + π i .skew • tailEnv p (tailNe w h4) i)

open Sarkozy.Structured

/-- The variation law of a nonnegative sum of diagonal probability laws
is its normalized mixture, with scalar normalizer equal to the sum of the weights. -/
theorem variation_eq_weightedCompletion {X : Type} [Fintype X] [DecidableEq X]
    {J : Type} [Fintype J] (K : SlotMeasure X) (c : J → ℝ) (hc : ∀ i, 0 ≤ c i)
    (μ : J → FiniteLaw (Slot → X)) (hM : K = tildeMeasure c μ)
    (hp : 0 < totalVariation (lawDensity K)) :
    ∃ hpos : 0 < ∑ i, c i, variationLaw _ hp = weightedCompletion c hc hpos μ := by
  have hweight (z) : 0 ≤ lawDensity K z := by
    rw [hM]
    apply tildeMeasure_nonneg c hc μ
    intro y
    split <;> norm_num
  have hvar : totalVariation (lawDensity K) = ∑ i, c i := by
    rw [← tildeMeasure_mass c μ, ← hM, EnvelopeInputs.apply_eq_sum_lawDensity _ (fun _ => 1)]
    unfold totalVariation
    exact sum_congr rfl fun z _ => by rw [abs_of_nonneg (hweight z),mul_one]
  have hpos : 0 < ∑ i, c i := hvar ▸ hp
  refine ⟨hpos,FiniteLaw.ext fun z => ?_⟩
  have hs := signedIntegral_weightedCompletion c hc hpos μ
  have hx := congrArg (fun K : SlotMeasure X => lawDensity K z) hs
  rw [Structured.lawDensity_signedIntegral_eq, ← hM] at hx
  change _ = (∑ i, c i)⁻¹ * lawDensity K z at hx
  change |lawDensity K z| / totalVariation _ = _
  rw [abs_of_nonneg (hweight z),hvar,hx,div_eq_inv_mul]

/-- Unit mixed moment of the normalized variation of the *combined* physical
tail increment, exactly as used by the wrapping and matching density chains. -/
theorem tail_increment_moment (hp : 0 < totalVariation (lawDensity (tailIncrement w h4))) :
    MixedLpBound (variationLaw _ hp) (1200/17) 1 := by
  let c (i : UpIdx) := π i .sym + π i .skew
  let μ := diagonalLaw (tailNe w h4)
  have hc (i) : 0 ≤ c i := add_nonneg (recordPrice_nonneg w h4 i .sym) (recordPrice_nonneg w h4 i .skew)
  have hM : tailIncrement w h4 = tildeMeasure c μ := by
    unfold tailIncrement tildeMeasure
    exact sum_congr rfl fun i _ => by rw [tailEnv_eq_diagonalLaw, ← add_smul]
  obtain ⟨hpos,heq⟩ := variation_eq_weightedCompletion _ c hc μ hM hp
  have hbal := add_le_add (tail_packet_balance w h4 .sym) (tail_packet_balance w h4 .skew)
  rw [← add_mul,← sum_add_distrib,← sum_add_distrib] at hbal
  rw [heq]
  exact moment_of_balance w h4 c hc hpos hbal

end Sarkozy.RecordInduction.Production
