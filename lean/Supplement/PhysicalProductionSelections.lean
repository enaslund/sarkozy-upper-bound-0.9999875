module

public import Supplement.PhysicalProductionRaw
public import Sarkozy.CancellationSteps.Paper
public import Sarkozy.Comparison.AnalyticStage
public import Mathlib.Data.Nat.Squarefree

/-! Before bracket reduction, the small tail selections have total raw mass at most their conductor cutoff. -/
@[expose] public section

namespace Sarkozy.RecordInduction.Production

open Finset Sarkozy.CancellationSteps Sarkozy.ComparisonLawPaper Sarkozy.TheoremC Sarkozy.Structured
  Sarkozy.RecordInduction.TailIdentification Sarkozy.RecordExpansion Sarkozy.PartV Sarkozy.PartVLaws

/-- The product of a subset of the physical tail identifies that subset. -/
theorem tail_subset_product_injective (L : ℕ) :
    Function.Injective (fun T : Finset (PaperJt L) => ∏ j ∈ T, paperTail L j) := by
  let e : PaperJt L ↪ ℕ := ⟨paperTail L,Subtype.val_injective⟩
  have hf (T : Finset (PaperJt L)) : (∏ j ∈ T, paperTail L j).primeFactors = T.map e := by
    have hprime : ∀ q ∈ T.map e, Nat.Prime q := by
      intro q hq
      obtain ⟨j,_,rfl⟩ := mem_map.mp hq
      exact paperTail_prime j
    convert Nat.primeFactors_prod hprime using 1
    rw [prod_map]
    rfl
  intro S T h
  apply map_injective e
  rw [← hf,← hf]
  exact congrArg Nat.primeFactors h

/-- At most M distinct tail subsets can have prime product at most M, including the empty subset. -/
theorem small_tail_card (L M : ℕ) :
    (univ.filter (fun T : Finset (PaperJt L) => (∏ j ∈ T, paperTail L j) ≤ M)).card ≤ M := by
  have hc : (univ.filter (fun T : Finset (PaperJt L) => (∏ j ∈ T, paperTail L j) ≤ M)).card ≤
      (Icc 1 M).card := by
    apply card_le_card_of_injOn (fun T : Finset (PaperJt L) => ∏ j ∈ T, paperTail L j) _
      (tail_subset_product_injective L).injOn
    intro T hT
    exact mem_Icc.mpr ⟨prod_pos (fun j _ => (paperTail_prime j).pos),(mem_filter.mp hT).2⟩
  simpa using hc

/-- Each selected prime may carry a record in a dependent finite catalogue.
Once the raw total at each prime is at most one, all choices over all
small tail subsets together cost at most M. -/
theorem small_tail_mass (L M : ℕ) {R : PaperJt L → Type} [∀ j, Fintype (R j)]
    (weight : (j : PaperJt L) → R j → ℝ) (hw : ∀ j i, 0 ≤ weight j i)
    (hp : ∀ j, (∑ i, weight j i) ≤ 1) :
    ∑ T ∈ univ.filter (fun T : Finset (PaperJt L) => (∏ j ∈ T, paperTail L j) ≤ M),
      ∑ σ : (j : T) → R j.val, ∏ j : T, weight j.val (σ j) ≤ (M:ℝ) := by
  classical
  have hterm (T : Finset (PaperJt L)) : (∑ σ : (j : T) → R j.val, ∏ j : T, weight j.val (σ j)) ≤ 1 := by
    rw [← Fintype.prod_sum]
    exact prod_le_one₀ (fun j _ => sum_nonneg fun i _ => hw j.val i) (fun j _ => hp j.val)
  calc _ ≤ ∑ _T ∈ univ.filter (fun T : Finset (PaperJt L) => (∏ j ∈ T, paperTail L j) ≤ M), (1:ℝ) :=
         sum_le_sum fun T _ => hterm T
       _ ≤ _ := by
         simp only [sum_const,nsmul_eq_mul,mul_one]
         exact_mod_cast small_tail_card L M

/-- The literal raw weight of either symmetric or skew record, before invoking its price. -/
noncomputable def tailRoleWeight (w : Target.Weil) (L : ℕ) (j : PaperJt L) (c : UpIdx × ChangeType) : ℝ :=
  totalVariation (lawDensity (changePart c.2 (atomRecordDelta w (P4_le_paperTail j) c.1)))

/-- All 392 records and both change types may be used in a small tail selection.
The sum of their actual raw variation products is bounded by the real conductor cutoff. -/
theorem physical_small_tail_mass (w : Target.Weil) (L : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ∑ T ∈ univ.filter (fun T : Finset (PaperJt L) => (∏ j ∈ T, paperTail L j : ℕ) ≤ ⌊x⌋₊),
      ∑ σ : T → UpIdx × ChangeType, ∏ j : T, tailRoleWeight w L j.val (σ j) ≤ x := by
  refine (small_tail_mass L ⌊x⌋₊ (tailRoleWeight w L) (fun j c => totalVariation_nonneg _) ?_).trans (Nat.floor_le hx)
  intro j
  rw [Fintype.sum_prod_type]
  change rawTail w (P4_le_paperTail j) ≤ _
  have hn : 0 ≤ rawTail w (P4_le_paperTail j) := sum_nonneg fun i _ => sum_nonneg fun e _ => totalVariation_nonneg _
  have h := raw_tail_copies_le_one w (P4_le_paperTail j)
  exact (le_mul_of_one_le_left hn (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))).trans h

open Sarkozy.AnalyticStage

/-- Summing the raw tail selections preserves the stated density-linear error exponent. -/
theorem physical_small_tail_error (w : Target.Weil) (L : ℕ) {N α : ℝ} (hN : 1 ≤ N) (ha : 0 ≤ α) :
    (∑ T ∈ univ.filter (fun T : Finset (PaperJt L) => (∏ j ∈ T, paperTail L j : ℕ) ≤ ⌊N^τ⌋₊),
      ∑ s : T → UpIdx × ChangeType, ∏ j : T, tailRoleWeight w L j.val (s j)) *
        (N ^ (-γ * β / 2 + 72 * δ) * α) ≤ N ^ (-σ) * α := by
  have hp : 0 < N := zero_lt_one.trans_le hN
  calc _ ≤ N ^ τ * (N ^ (-γ * β / 2 + 72 * δ) * α) :=
         mul_le_mul_of_nonneg_right (physical_small_tail_mass w L (Real.rpow_nonneg hp.le _))
           (mul_nonneg (Real.rpow_nonneg hp.le _) ha)
       _ = N ^ (τ+(-γ * β / 2 + 72 * δ)) * α := by rw [← mul_assoc,← Real.rpow_add hp]
       _ ≤ N ^ (-σ)*α := mul_le_mul_of_nonneg_right
         (Real.rpow_le_rpow_of_exponent_le hN (by linarith only [S1])) ha

end Sarkozy.RecordInduction.Production
