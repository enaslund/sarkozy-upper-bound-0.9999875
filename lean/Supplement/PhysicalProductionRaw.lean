module

public import Supplement.PhysicalEnvelopeIdentificationTailAtom
public import Sarkozy.Structured.EnvelopeE1

/-! Total variations of the actual twelve-query changes before taking their brackets or prices. -/
@[expose] public section

namespace Sarkozy.RecordInduction.Production

open Finset Sarkozy.PartV Sarkozy.UpperComparison Sarkozy.TailPrices Sarkozy.ComparisonLawPaper
  Sarkozy.TheoremC Sarkozy.RecordExpansion Sarkozy.Structured Sarkozy.RecordInduction.TailIdentification

private theorem raw_schedule : ∀ i : UpIdx,
    0 ≤ tailWQ i ∧ (paperFate i ≠ .kept → 2 ≤ upperDeg i) := by decide +kernel

private theorem raw_weights : 4 * ∑ i : UpIdx, tailWQ i ≤ 2^50 := by decide +kernel

private theorem scaled_diff_variation {X : Type} [Fintype X] [DecidableEq X]
    (mu nu : FiniteLaw (Slot → X)) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    totalVariation (lawDensity (a • signedIntegral mu.weight - b • signedIntegral nu.weight)) ≤ a+b := by
  calc ∑ z, |lawDensity (a • signedIntegral mu.weight - b • signedIntegral nu.weight) z| ≤
        ∑ z, (a*mu.weight z + b*nu.weight z) := by
         refine sum_le_sum fun z _ => ?_
         change |a*lawDensity (signedIntegral mu.weight) z - b*lawDensity (signedIntegral nu.weight) z| ≤ _
         rw [lawDensity_signedIntegral_eq,lawDensity_signedIntegral_eq]
         simpa only [abs_of_nonneg (mul_nonneg ha (mu.nonneg z)),abs_of_nonneg (mul_nonneg hb (nu.nonneg z))]
           using abs_sub (a*mu.weight z) (b*nu.weight z)
       _ = a+b := by rw [sum_add_distrib,← mul_sum,← mul_sum,mu.total,nu.total,mul_one,mul_one]

/-- Taking the symmetric or skew part of a signed slot measure contracts its total variation. -/
theorem changePart_variation_le {X : Type} [Fintype X] [DecidableEq X] (e : ChangeType) (K : SlotMeasure X) :
    totalVariation (lawDensity (changePart e K)) ≤ totalVariation (lawDensity K) := by
  let refl : (Slot → X) ≃ (Slot → X) :=
    ⟨fun z => z ∘ reservedCut.flip,fun z => z ∘ reservedCut.flip,comp_flip_flip _,comp_flip_flip _⟩
  have hr : ∑ z, |lawDensity K (z ∘ reservedCut.flip)| = ∑ z, |lawDensity K z| :=
    refl.sum_comp (fun z => |lawDensity K z|)
  calc ∑ z, |lawDensity (changePart e K) z| ≤
        ∑ z, (1/2:ℝ) * (|lawDensity K z| + |lawDensity K (z ∘ reservedCut.flip)|) := by
         refine sum_le_sum fun z _ => ?_
         cases e
         · rw [changePart,symPart,lawDensity_smul,lawDensity_add,lawDensity_reflect,abs_mul,
             abs_of_nonneg (by norm_num : 0 ≤ (1/2:ℝ))]
           exact mul_le_mul_of_nonneg_left (abs_add_le ..) (by norm_num)
         · rw [changePart,skewPart,lawDensity_smul,abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (1/2:ℝ))]
           change 1/2 * |lawDensity K z - lawDensity (reflect _ K) z| ≤ _
           rw [lawDensity_reflect]
           exact mul_le_mul_of_nonneg_left (abs_sub ..) (by norm_num)
       _ = _ := by rw [← mul_sum,sum_add_distrib,hr]; unfold totalVariation; ring

variable {p : ℕ} [Fact p.Prime] (w : Target.Weil) (h4 : P4 ≤ p)

local notation "r" => tailR p
local notation "P" => upPoly tailWeights (tailR p)
local notation "Δ" => atomRecordDelta w h4

/-- The unpriced sum of variations of all CP4 symmetric and skew changes at a tail prime. -/
noncomputable def rawTail (w : Target.Weil) (h4 : P4 ≤ p) : ℝ :=
  ∑ i : UpIdx, ∑ e : ChangeType, totalVariation (lawDensity (changePart e (atomRecordDelta w h4 i)))

private theorem raw_one_record (i : UpIdx) :
    totalVariation (lawDensity (Δ i)) ≤ 2*(tailWQ i : ℝ)*r^2 := by
  have hw : 0 ≤ (tailWQ i : ℝ) := by exact_mod_cast (raw_schedule i).1
  have hr := tailR_nonneg p
  by_cases hk : paperFate i = .kept
  · simp only [atomRecordDelta,retained,selectedComponent,hk,reduceCtorEq,↓reduceIte,↓reduceDIte,sub_self]
    change (∑ _ : Slot → ZMod p, |(0:ℝ)|) ≤ _
    simpa only [abs_zero,sum_const_zero] using (show (0:ℝ) ≤ 2*(tailWQ i : ℝ)*r^2 from by positivity)
  · have hP := one_le_upPoly tailWeights hr
    have ha := upCoeff_nonneg tailWeights hr i
    have hc : retained r i ≤ upCoeff tailWeights r i := by
      unfold retained
      split_ifs <;> first | exact ha | exact le_rfl
    have h := scaled_diff_variation (selectedComponent (tailNe w h4) (physicalReplacements w h4) i)
      (upComponent (tailFieldLaws p (tailNe w h4)) i)
      (div_nonneg (retained_nonneg hr i) (zero_le_one.trans hP)) (div_nonneg ha (zero_le_one.trans hP))
    apply h.trans
    have hcoeff : upCoeff tailWeights r i ≤ (tailWQ i : ℝ)*r^2 := by
      rw [upCoeff_tail]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr ((TailPrices.tailR_le h4).trans (by norm_num))
        ((raw_schedule i).2 hk)) hw
    have ha' := (div_le_self (retained_nonneg hr i) hP).trans (hc.trans hcoeff)
    have hb' := (div_le_self ha hP).trans hcoeff
    linarith only [ha',hb']

/-- The total raw variation, before any operator reduction, is at most 2^50/p. -/
theorem raw_tail_le : rawTail w h4 ≤ 2^50 / (p:ℝ) := by
  have hr2 : r^2 = 1 / (p:ℝ) := by rw [PartV.tailR_eq,div_pow,one_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  have hweight : 4*(∑ i : UpIdx, (tailWQ i : ℝ)) ≤ (2:ℝ)^50 := by exact_mod_cast raw_weights
  calc rawTail w h4 ≤ ∑ i : UpIdx, 4 * (tailWQ i : ℝ) * r^2 := by
         unfold rawTail
         refine sum_le_sum fun i _ => ?_
         rw [sum_changeType]
         have ha := (changePart_variation_le .sym (Δ i)).trans (raw_one_record w h4 i)
         have hb := (changePart_variation_le .skew (Δ i)).trans (raw_one_record w h4 i)
         linarith only [ha,hb]
       _ ≤ 2^50/(p:ℝ) := by
         rw [← sum_mul,← mul_sum,hr2,mul_one_div]
         exact div_le_div_of_nonneg_right hweight (Nat.cast_nonneg _)

/-- The cutoff 2^512 leaves room for 2^462 copies of the two physical CP4 change roles at each prime. -/
theorem raw_tail_copies_le_one : 2^462 * rawTail w h4 ≤ 1 := by
  have hp : (0:ℝ) < p := by exact_mod_cast (Nat.Prime.pos Fact.out : 0 < p)
  have hcut : (2:ℝ)^512 ≤ p := by exact_mod_cast (show 2^512 ≤ p from h4)
  calc 2^462 * rawTail w h4 ≤ 2^462 * (2^50/(p:ℝ)) :=
         mul_le_mul_of_nonneg_left (raw_tail_le w h4) (by positivity)
       _ ≤ 1 := by rw [← mul_div_assoc,← pow_add]; exact (div_le_one hp).mpr hcut

end Sarkozy.RecordInduction.Production
