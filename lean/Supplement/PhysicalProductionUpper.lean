module

public import Supplement.PhysicalProductionTailPacket
public import Supplement.PhysicalProductionUpperGate
public import Supplement.PhysicalUpperRecordsPaper
public import Sarkozy.DensityMoments.UpperGates

/-! Unit mixed moments for the normalized record packets on all 310 selected upper bands. -/
@[expose] public section

namespace Sarkozy.RecordInduction.Production

open Finset Sarkozy.PartV Sarkozy.TheoremC Sarkozy.Labellings Sarkozy.RecordExpansion
  Sarkozy.UpperComparison Sarkozy.ComparisonLawPaper Sarkozy.EnvelopeEnergiesPaper

private theorem exceptional_upper_schedule : ∀ i : UpIdx,
    (i.2.1 = (.L,.L) → upperFate i = .kept) ∧
    (i.2.1 = (.C,.C) → upperFate i = .deleted) := by decide +kernel

private theorem exceptional_count : exceptionalPatterns.card = 10 := by decide +kernel

private def foldedLR : UpIdx := (false,⟨(.L,.R),((),(0,0))⟩)

private theorem upper_ordinary_witness : foldedLR ∈ ordinaryPatterns ∧
    upperFate foldedLR = .deleted := by decide +kernel

private theorem upper_cost_bound {Q : ℕ} (hQ : 0 < Q) (hlog : Real.log Q ≤ 886) :
    typedCost 70 (1200/17) 72 72 Q ≤ 2*10^11 := by
  have h := (DensityMoments.upper_mixture_bound (by exact_mod_cast hQ) hlog).1
  apply (constant_pattern_cost Q).trans
  norm_num1 at h ⊢
  linarith only [h]

section Block

variable {ι : Type} [Fintype ι] [DecidableEq ι] (pr : ι → ℕ) [∀ j, Fact (pr j).Prime]
  (hne : UpperNonempty pr)

local notation "μ" => recordDiagonal (upperBlockFieldLaws pr hne)

theorem upper_diagonal_uniform (i : UpIdx) : HasUniformMarginals (μ i) := by
  intro v f
  rcases i with ⟨b,⟨t,φ⟩⟩
  cases b <;> rw [recordDiagonal,expect_emit]
  · exact blockGraphLaw_vertex_uniform pr _ (hne.one _ _) _ _
  · exact blockGraphLaw_vertex_uniform pr _ (hne.two _ _) _ _

theorem upper_diagonal_L70 (hp : ∀ j, 64 ≤ pr j) (i : UpIdx)
    (hL : i.2.1 ≠ (.L,.L)) (hC : i.2.1 ≠ (.C,.C)) : MixedLpBound (μ i) 70 1 := by
  rcases i with ⟨b,⟨t,φ⟩⟩
  cases b
  · exact mixedLpBound_emit_tensor (fun j => graphLaw _ (hne.one _ _ j)) _
      (by norm_num) (fun j => graph_diagonal_L70 (hp j) t φ (hne.one _ _ j) hL hC)
  · exact mixedLpBound_emit_tensor (fun j => graphLaw _ (hne.two _ _ j)) _
      (by norm_num) (fun j => graph_diagonal_L70 (hp j) t φ (hne.two _ _ j) hL hC)

variable {pr hne} {W : UpperWeights} {r : ℝ} (K : UpperAtomInputs pr hne W r)

private theorem upper_bad_sym (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    ∑ i ∈ exceptionalPatterns, K.piT i .sym ≤ 10 * (W.w .C .C + W.v .C .C) * r^6 / upPoly W r := by
  have hP := zero_le_one.trans (one_le_upPoly W hr)
  have hA := add_nonneg (W.w_nonneg .C .C) (W.v_nonneg .C .C)
  let a := W.w .C .C + W.v .C .C
  have hpt (i : UpIdx) (hi : i ∈ exceptionalPatterns) : K.piT i .sym ≤ a*r^6 / upPoly W r := by
    rcases (mem_filter.mp hi).2 with h | h
    · simp only [UpperAtomInputs.piT,(exceptional_upper_schedule i).2 h,reduceCtorEq,
        ↓reduceIte]
      apply div_le_div_of_nonneg_right _ hP
      rcases i with ⟨b,⟨t,φ⟩⟩
      change t = (.C,.C) at h
      subst t
      cases b
      · change W.v .C .C * r^7 ≤ _
        exact mul_le_mul (le_add_of_nonneg_left (W.w_nonneg _ _))
          (pow_le_pow_of_le_one hr hr1 (by decide)) (pow_nonneg hr _) hA
      · change W.w .C .C * r^6 ≤ _
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (W.v_nonneg _ _)) (pow_nonneg hr _)
    · simp only [UpperAtomInputs.piT,(exceptional_upper_schedule i).1 h,reduceCtorEq,↓reduceIte]
      exact div_nonneg (mul_nonneg hA (pow_nonneg hr _)) hP
  apply (sum_le_sum hpt).trans
  simp only [sum_const,exceptional_count,nsmul_eq_mul,Nat.cast_ofNat]
  dsimp only [a]
  ring_nf
  rfl

private theorem upper_bad_skew :
    ∑ i ∈ exceptionalPatterns, K.piT i .skew = 0 := by
  apply sum_eq_zero
  intro i hi
  rcases (mem_filter.mp hi).2 with h | h
  · simp [UpperAtomInputs.piT,(exceptional_upper_schedule i).2 h]
  · simp [UpperAtomInputs.piT,(exceptional_upper_schedule i).1 h]

private theorem upper_good_sym (hr : 0 ≤ r) :
    W.v .L .R * r^3 / upPoly W r ≤ ∑ i ∈ ordinaryPatterns, K.piT i .sym := by
  have h := single_le_sum (fun i _ => K.piT_nonneg hr i .sym) upper_ordinary_witness.1
  have hleft : K.piT foldedLR .sym = W.v .L .R * r^3 / upPoly W r := by
    unfold UpperAtomInputs.piT
    rw [upper_ordinary_witness.2]
    simp [upCoeff,foldedLR,PType.deg]
  rwa [hleft] at h

variable {k : Fin 310}

private theorem upper_scalar (hr : 0 ≤ r)
    (hscale : (Nat.sqrt (UpperScale.base k).start : ℝ) * r ≤ 1) :
    10 * ((UpperScale.weights k).w .C .C + (UpperScale.weights k).v .C .C) * r^6 * (2*10^11) ≤
      (UpperScale.weights k).v .L .R * r^3 := by
  let a := (UpperScale.weights k).w .C .C + (UpperScale.weights k).v .C .C
  let v := (UpperScale.weights k).v .L .R
  let s : ℝ := Nat.sqrt (UpperScale.base k).start
  have hg : 4 * a * 10^12 ≤ v*s^3 := by
    dsimp [a,v,s,UpperScale.weights,UpperRecords.CompletionRecord.weights]
    exact_mod_cast upper_folded_LR_gate k
  have ha : 0 ≤ a := add_nonneg ((UpperScale.weights k).w_nonneg _ _) ((UpperScale.weights k).v_nonneg _ _)
  have hv : 0 ≤ v := (UpperScale.weights k).v_nonneg _ _
  have hs : 0 ≤ s := Nat.cast_nonneg _
  have hcube : (s*r)^3 ≤ 1 := (pow_le_pow_left₀ (mul_nonneg hs hr) hscale 3).trans_eq (one_pow 3)
  have hx : (10*(2*10^11)*a)*r^3 ≤ v := by
    calc (10*(2*10^11)*a)*r^3 ≤ (4*a*10^12)*r^3 := by
           exact mul_le_mul_of_nonneg_right (by linarith only [ha]) (pow_nonneg hr _)
         _ ≤ (v*s^3)*r^3 := mul_le_mul_of_nonneg_right hg (pow_nonneg hr _)
         _ = v*(s*r)^3 := by ring
         _ ≤ v := mul_le_of_le_one_right hv hcube
  calc 10*a*r^6*(2*10^11) = ((10*(2*10^11)*a)*r^3)*r^3 := by ring
       _ ≤ v*r^3 := mul_le_mul_of_nonneg_right hx (pow_nonneg hr _)

variable (U : UpperAtomInputs pr hne (UpperScale.weights k) r)

/-- A folded LR deletion supplies the good mass. Changed-record prices may be
any admissible upper prices. -/
theorem upper_packet_balance (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hscale : (Nat.sqrt (UpperScale.base k).start : ℝ) * r ≤ 1)
    (hlog : Real.log (Fintype.card (BlockLabel pr)) ≤ 886) (e : ChangeType) :
    (∑ i ∈ exceptionalPatterns, U.piT i e) * typedCost 70 (1200/17) 72 72 (Fintype.card (BlockLabel pr)) ≤
      ∑ i ∈ ordinaryPatterns, U.piT i e := by
  cases e
  · apply le_trans _ (upper_good_sym U hr)
    have hcost0 : 0 ≤ typedCost 70 (1200/17) 72 72 (Fintype.card (BlockLabel pr)) := by
      unfold typedCost
      positivity [coarseGapConstant_pos (by norm_num : (0:ℝ) < 70/(1200/17)) (ℓ := (72:ℝ)/(1200/17))]
    have hx := mul_le_mul (upper_bad_sym U hr hr1) (upper_cost_bound Fintype.card_pos hlog)
      hcost0 (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (add_nonneg
        ((UpperScale.weights k).w_nonneg _ _) ((UpperScale.weights k).v_nonneg _ _))) (pow_nonneg hr _))
        (zero_le_one.trans (one_le_upPoly _ hr)))
    rw [div_mul_eq_mul_div] at hx
    exact hx.trans (div_le_div_of_nonneg_right (upper_scalar hr hscale) (zero_le_one.trans (one_le_upPoly _ hr)))
  · rw [upper_bad_skew,zero_mul]
    exact sum_nonneg fun i _ => U.piT_nonneg hr i .skew

/-- The combined comparison envelope on the original upper graph law. -/
noncomputable def upperIncrement : SlotMeasure (BlockLabel pr) :=
  ∑ i, (U.piT i .sym • upperEnv pr hne i + U.piT i .skew • upperEnv pr hne i)

end Block

open Sarkozy.BlockSpecPaper Sarkozy.RecordInduction.Selected Sarkozy.RecordInduction.Selected.Repair

private theorem physical_upper_scale (b : UpperPrice.UpperBlock) :
    (BlockSpecPaper.blockScale b.2.val ≤ 1) ∧ (Nat.sqrt (UpperScale.base b.1).start : ℝ)*BlockSpecPaper.blockScale b.2.val ≤ 1 := by
  have hstart := siteStart_le_blockLeast b.2.val
  rw [site b] at hstart
  change (PartV.bandOf b.1).1 ≤ _ at hstart
  have hfirst : (UpperScale.base b.1).start = (PartV.bandOf b.1).1 :=
    congrArg Prod.fst (UpperRecords.CompletionData.record_endpoints b.1)
  have hs : (Nat.sqrt (UpperScale.base b.1).start : ℝ)^2 ≤ blockLeast b.2.val := by
    exact_mod_cast (Nat.sqrt_le' _).trans (hfirst ▸ hstart)
  have hleast : (1:ℝ) ≤ blockLeast b.2.val := by
    exact_mod_cast (le_trans (by decide : (1:ℕ) ≤ 2^24) (two_pow_24_le_blockLeast b.2.val))
  have hr := blockScale_pos b.2.val
  have ht := blockScale_sq_mul b.2.val
  have h1 := mul_le_mul_of_nonneg_left hs (sq_nonneg (BlockSpecPaper.blockScale b.2.val))
  have h2 := mul_le_mul_of_nonneg_left hleast (sq_nonneg (BlockSpecPaper.blockScale b.2.val))
  constructor
  · nlinarith only [h2,ht,sq_nonneg (BlockSpecPaper.blockScale b.2.val-1)]
  · nlinarith only [h1,ht,sq_nonneg ((Nat.sqrt (UpperScale.base b.1).start : ℝ)*BlockSpecPaper.blockScale b.2.val-1)]

private theorem physical_upper_log (b : UpperPrice.UpperBlock) :
    Real.log (Fintype.card (BlockLabel (primes b.2.val))) ≤ 886 := by
  have ht := (PaperNumbers.paperCell_budget b.2.val).2 b.1 (site b)
  have hc : Fintype.card (BlockLabel (primes b.2.val)) = ∏ j, primes b.2.val j := by
    simp only [BlockLabel,Fintype.card_pi,ZMod.card]
  rw [hc,Nat.cast_prod,Real.log_prod]
  · exact ht.trans (by exact_mod_cast (UpperRecords.band_budget b.1).2)
  · intro j _
    exact Nat.cast_ne_zero.mpr (Nat.Prime.ne_zero (Fact.out : (primes b.2.val j).Prime))

private theorem physical_upper_primes (b : UpperPrice.UpperBlock) : ∀ j, 64 ≤ primes b.2.val j :=
  fun j => (le_trans (by decide : 64 ≤ 2^24) (two_pow_24_le_blockLeast b.2.val)).trans
    (blockLeast_le b.2.val j)

variable (b : UpperPrice.UpperBlock) {hne : UpperNonempty (primes b.2.val)}
  (U : UpperAtomInputs (primes b.2.val) hne (UpperScale.weights b.1) (BlockSpecPaper.blockScale b.2.val))

private theorem physical_upper_balance (e : ChangeType) :
    (∑ i ∈ exceptionalPatterns, U.piT i e) *
      typedCost 70 (1200/17) 72 72 (Fintype.card (BlockLabel (primes b.2.val))) ≤
      ∑ i ∈ ordinaryPatterns, U.piT i e :=
  upper_packet_balance U (blockScale_pos b.2.val).le (physical_upper_scale b).1
    (physical_upper_scale b).2 (physical_upper_log b) e

/-- Both normalized symmetric and skew packets on every physical upper block have
unit mixed moment up to density exponent 51/50. -/
theorem upper_packet_moment (e : ChangeType) (hpos : 0 < ∑ i, U.piT i e) :
    MixedLpBound (weightedCompletion (fun i => U.piT i e) (fun i => U.piT_nonneg (blockScale_pos _).le i e)
      hpos (recordDiagonal (upperBlockFieldLaws (primes b.2.val) hne))) (1200/17) 1 :=
  record_packet_moment _ (upper_diagonal_uniform _ hne) (upper_diagonal_L70 _ _ (physical_upper_primes b))
    _ _ hpos (physical_upper_balance b U e)

open Sarkozy.Structured

/-- Unit mixed moment of the normalized variation of the combined physical
upper CP4 increment. -/
theorem upper_increment_moment (hp : 0 < totalVariation (lawDensity (upperIncrement U))) :
    MixedLpBound (variationLaw _ hp) (1200/17) 1 := by
  let c (i : UpIdx) := U.piT i .sym + U.piT i .skew
  let μ := recordDiagonal (upperBlockFieldLaws (primes b.2.val) hne)
  have hc (i) : 0 ≤ c i := add_nonneg (U.piT_nonneg (blockScale_pos _).le i _) (U.piT_nonneg (blockScale_pos _).le i _)
  have hM : upperIncrement U = tildeMeasure c μ := by
    unfold upperIncrement tildeMeasure
    refine sum_congr rfl fun i _ => ?_
    rw [show upperEnv (primes b.2.val) hne i = signedIntegral (μ i).weight from diagonal_eq_record _ _,← add_smul]
  obtain ⟨hpos,heq⟩ := variation_eq_weightedCompletion _ c hc μ hM hp
  rw [heq]
  have hbal := add_le_add (physical_upper_balance b U .sym) (physical_upper_balance b U .skew)
  rw [← add_mul,← sum_add_distrib,← sum_add_distrib] at hbal
  exact record_packet_moment _ (upper_diagonal_uniform _ hne) (upper_diagonal_L70 _ _ (physical_upper_primes b))
    c hc hpos hbal

end Sarkozy.RecordInduction.Production
