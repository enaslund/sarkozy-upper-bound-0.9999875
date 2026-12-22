module

public import Sarkozy.PositiveRoots.RootProduct
public import Sarkozy.L20Cap.Mellin

/-! The quartic trace of two distinct ordered label pairs in the three
possible coincidence patterns, including the exact equal-pair spike. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.Tilt
open Finset Sarkozy.PositiveRoots Sarkozy.L20Cap Sarkozy.Labellings

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem score_swap (a b : F×F) : pairScore a b.swap = pairScore a b := by
  unfold pairScore psiP
  congr 1
  exact sum_congr rfl fun z _ => by dsimp; ring

theorem score_swap_first (a b : F×F) : pairScore a.swap b = pairScore a b := by
  rw [pairScore_comm a.swap,score_swap,pairScore_comm]

/-- When both pairs are the same (up to order), all but two summands equal one. -/
theorem spike_score {a b : F} (hab : a ≠ b) :
    pairScore (a,b) (a,b) = ((Fintype.card F : ℝ)-2)/Real.sqrt (Fintype.card F) := by
  have hterm (z : F) : psiP (a,b) z * psiP (a,b) z =
      1 - (if z=a then (1:ℝ) else 0) - (if z=b then 1 else 0) := by
    rw [← sq,psiP,mul_pow,chi_sub_sq,chi_sub_sq]
    by_cases ha : z=a <;> by_cases hb : z=b <;> simp_all [eq_comm (a:=a) (b:=z),eq_comm (a:=b) (b:=z)]
  unfold pairScore
  rw [sum_congr rfl fun z _ => hterm z,sum_sub_distrib,sum_sub_distrib]
  simp
  ring

/-- A single cross-coincidence deletes one term of the two-root character sum. -/
theorem one_collision_score (hF : ringChar F ≠ 2) {a b c : F} (hbc : b ≠ c) :
    |pairScore (a,b) (a,c)| ≤ 2 / Real.sqrt (Fintype.card F) := by
  let f : F → ℝ := fun z => chi (z-b)*chi (z-c)
  have hterm (z : F) : psiP (a,b) z * psiP (a,c) z = if z=a then 0 else f z := by
    change chi (z-a)*chi (z-b)*(chi (z-a)*chi (z-c)) = _
    rw [show chi (z-a)*chi (z-b)*(chi (z-a)*chi (z-c)) = chi (z-a)^2*f z by dsimp only [f]; ring,
      chi_sub_sq]
    by_cases h : z=a
    · subst z; simp
    · simp [h,Ne.symm h]
  have hf : ∑ z,f z = -1 := by simpa only [f,hbc,↓reduceIte] using sum_chi_mul_chi hF b c
  have hf1 : |f a| ≤ 1 := by
    rw [show |f a| = |chi (a-b)| * |chi (a-c)| by exact abs_mul _ _]
    simpa only [one_mul] using mul_le_mul (abs_chi_le_one _) (abs_chi_le_one _) (abs_nonneg _) zero_le_one
  unfold pairScore
  rw [abs_div,abs_of_nonneg (Real.sqrt_nonneg _),sum_congr rfl fun z _ => hterm z,sum_ite_ne,hf]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  exact (abs_sub _ _).trans (by norm_num only [abs_neg,abs_one]; linarith only [hf1])

/-- Four distinct roots give the even-degree form of Weil's bound. -/
theorem four_distinct_score (hW : WeilBound F) {a b c d : F}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    |pairScore (a,b) (c,d)| ≤ 2 + 1 / Real.sqrt (Fintype.card F) := by
  let S : Finset F := {a,b,c,d}
  have hS : S.card = 4 := by simp [S,hab,hac,had,hbc,hbd,hcd]
  have hraw : ∑ z,psiP (a,b) z*psiP (c,d) z = (rootSum S : ℝ) := by
    unfold rootSum
    rw [Int.cast_sum]
    refine sum_congr rfl fun z _ => ?_
    change _ = chi (∏ t ∈ S,(z-t))
    have ha : a ∉ ({b,c,d}:Finset F) := by simp [hab,hac,had]
    have hb : b ∉ ({c,d}:Finset F) := by simp [hbc,hbd]
    rw [show S = {a,b,c,d} from rfl,prod_insert ha,prod_insert hb,prod_pair hcd]
    simp only [chi_mul,psiP]
    ring
  have h := weil_even hW (S:=S) (by rw [hS]; decide) (by rw [hS]; decide)
  rw [hS] at h
  norm_num only [Nat.cast_ofNat,show (4:ℝ)-2=2 by norm_num] at h
  have hs : 0 < Real.sqrt (Fintype.card F) := Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos)
  unfold pairScore
  rw [hraw,abs_div,abs_of_pos hs,div_le_iff₀ hs,add_mul,one_div,inv_mul_cancel₀ hs.ne']
  have htri := abs_sub_abs_le_abs_sub (rootSum S:ℝ) (-1)
  norm_num only [abs_neg,abs_one,sub_neg_eq_add] at htri
  linarith only [h,htri]

/-- Outside an equal-unordered-pair spike the quartic score is bounded on
the support of the two component laws, even when their twelve-label join fails. -/
theorem ordinary_score (hF : ringChar F ≠ 2) (w : WeilBound F) {a b c d : F}
    (hab : a ≠ b) (hcd : c ≠ d) (hn : ¬((c,d)=(a,b) ∨ (c,d)=(b,a))) :
    |pairScore (a,b) (c,d)| ≤ 2+1/Real.sqrt (Fintype.card F) := by
  have hs : 1 ≤ Real.sqrt (Fintype.card F) := Real.one_le_sqrt.mpr (by exact_mod_cast Fintype.card_pos)
  have htwo : 2 / Real.sqrt (Fintype.card F) ≤ 2+1/Real.sqrt (Fintype.card F) := by
    rw [div_le_iff₀ (by linarith : 0 < Real.sqrt (Fintype.card F)),add_mul,div_mul_cancel₀ _ (by linarith)]
    linarith
  by_cases hac : a=c
  · subst c
    exact (one_collision_score hF (by rintro rfl; exact hn (Or.inl rfl))).trans htwo
  by_cases had : a=d
  · subst d
    rw [← score_swap (a,b) (c,a)]
    exact (one_collision_score hF (by rintro rfl; exact hn (Or.inr rfl))).trans htwo
  by_cases hbc : b=c
  · subst c
    rw [← score_swap_first (a,b) (b,d)]
    exact (one_collision_score hF (by rintro rfl; exact hn (Or.inr rfl))).trans htwo
  by_cases hbd : b=d
  · subst d
    rw [← score_swap_first (a,b) (c,b),← score_swap (a,b).swap (c,b)]
    exact (one_collision_score hF hac).trans htwo
  exact four_distinct_score w hab hac had hbc hbd hcd

end Sarkozy.RecordInduction.MiddleRoot.Tilt
