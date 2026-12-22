module

public import Supplement.SelectedMiddleCollisionSigns

/-! Signed pair laws for the physical collision-feature Gram on fold halves. -/

@[expose] public section

namespace Sarkozy.RecordInduction.VerifiedFold

open Finset Sarkozy.PrimeGram Sarkozy.SignedComponents Sarkozy.SignedEstimates
open Sarkozy.MiddleRecords (sum_ne_ne)

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
local notation "pF" => (Fintype.card F : ℝ)
local notation "χ" => quadraticChar F

/-- Weighted number of completions of fixed labels in positions zero and one. -/
noncomputable def foldPair01 (W : (Fin 3 → F) → ℝ) (a b : F) : ℝ :=
  ∑ z, if χ (z-a) = 1 ∧ b ≠ a ∧ b ≠ z then W ![a,b,z] else 0

theorem Enu_foldPair01 (W : (Fin 3 → F) → ℝ) (u : F → F → ℝ) :
    Enu (fun x => W x * u (x 0) (x 1)) =
      (∑ a, ∑ b, foldPair01 W a b * u a b)/Hcard (F := F) := by
  unfold Enu
  rw [←sum_div]
  congr 1
  have he (x : Fin 3 → F) : hfI x * (W x * u (x 0) (x 1)) =
      if HF x then (W x * u (x 0) (x 1)) else 0 := by
    by_cases hx : HF x <;> simp [hfI,hx]
  simp only [he]
  rw [sumHF]
  refine sum_congr rfl fun a _ => ?_
  unfold foldPair01
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  by_cases h : χ (z-a) = 1
  · simp only [h,ite_true,true_and]
    exact sum_congr rfl fun b _ => by split_ifs <;> simp
  · simp only [h,false_and,ite_false,zero_mul,sum_const_zero]

private theorem foldPair01_eq {a b : F} (hab : a ≠ b) (W : (Fin 3 → F) → ℝ) :
    foldPair01 W a b =
      (∑ z, if χ (z-a) = 1 then W ![a,b,z] else 0) -
      (if χ (b-a) = 1 then W ![a,b,b] else 0) := by
  unfold foldPair01
  have hpoint z : (if χ (z-a) = 1 ∧ b ≠ a ∧ b ≠ z then W ![a,b,z] else 0) =
      (if χ (z-a) = 1 then W ![a,b,z] else 0) -
      (if b = z then (if χ (b-a) = 1 then W ![a,b,b] else 0) else 0) := by
    by_cases hb : b = z
    · subst z; simp
    · simp [hab.symm,hb]
  rw [sum_congr rfl fun z _ => hpoint z,sum_sub_distrib]
  simp

private theorem foldPair01_diag (W : (Fin 3 → F) → ℝ) (a : F) : foldPair01 W a a = 0 := by
  simp [foldPair01]

/-- Number of completions with the first two coordinates fixed. -/
theorem foldPair01_one (hR : ringChar F ≠ 2) (a b : F) :
    foldPair01 (fun _ => 1) a b =
      (if a = b then 0 else (pF-2-(χ (b-a) : ℝ))/2) := by
  by_cases hab : a = b
  · subst b; simp [foldPair01_diag]
  rw [foldPair01_eq hab,sum_out,ite_eq_right hab]
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one,sumR_chi hR,add_zero]
  rcases quadraticChar_dichotomy (sub_ne_zero.mpr (Ne.symm hab)) with h | h <;> simp [h] <;> ring

/-- Signed completions with the final free edge carrying the half sign k. -/
theorem foldPair01_k (hR : ringChar F ≠ 2) (h3 : Fintype.card F % 4 = 3) (a b : F) :
    foldPair01 kSign a b = (if a = b then 0 else ((χ (b-a) : ℝ)-1)/2) := by
  by_cases hab : a = b
  · subst b; simp [foldPair01_diag]
  rw [foldPair01_eq hab,sum_out,ite_eq_right hab]
  change ((∑ z, (χ (z-b) : ℝ)) + (∑ z, (χ (z-a) : ℝ) * (χ (z-b) : ℝ)) - (χ (a-b) : ℝ))/2 -
    (if χ (b-a) = 1 then (χ (b-b) : ℝ) else 0) = _
  rw [sumR_chi hR,sumR_chi_mul_ne hR hab,chiR_swap h3 a b,sub_self,quadraticChar_zero]
  simp
  ring

/-- Signed completions with the fixed first edge carrying the half sign h. -/
theorem foldPair01_h (hR : ringChar F ≠ 2) (a b : F) :
    foldPair01 hSign a b = (if a = b then 0 else ((pF-2)*(χ (b-a) : ℝ)-1)/2) := by
  have he : foldPair01 hSign a b = (χ (b-a) : ℝ) * foldPair01 (fun _ => 1) a b := by
    unfold foldPair01
    rw [mul_sum]
    exact sum_congr rfl fun z _ => by split_ifs <;> simp [hSign]
  rw [he,foldPair01_one hR]
  by_cases hab : a = b
  · simp [hab]
  simp only [ite_eq_right hab]
  have h := chiR_sq_ne (sub_ne_zero.mpr (Ne.symm hab))
  nlinarith

/-- Number of completions fixing the two endpoint labels. -/
theorem Enu_foldPair02 (u : F → F → ℝ) :
    Enu (fun x => u (x 0) (x 2)) =
      (∑ a, ∑ b, (if χ (b-a) = 1 then pF-2 else 0) * u a b)/Hcard (F := F) := by
  unfold Enu
  rw [←sum_div]
  congr 1
  have he (x : Fin 3 → F) : hfI x * u (x 0) (x 2) =
      if HF x then u (x 0) (x 2) else 0 := by
    by_cases hx : HF x <;> simp [hfI,hx]
  simp only [he]
  rw [sumHF]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  by_cases h : χ (b-a) = 1
  · simp only [ite_eq_left h]
    change (∑ w, if w ≠ a ∧ w ≠ b then u a b else 0) = _
    rw [sum_ne_ne (ne_of_chi_one h).symm,sum_const,card_univ,nsmul_eq_mul]
    ring
  · simp only [h,ite_false,zero_mul]

/-- Reversing the three positions and negating every field element preserves the directed fold. -/
def reflectHalf : (Fin 3 → F) ≃ (Fin 3 → F) where
  toFun x i := -x i.rev
  invFun x i := -x i.rev
  left_inv x := funext fun i => by simp
  right_inv x := funext fun i => by simp

private theorem HF_reflect (x : Fin 3 → F) : HF (reflectHalf x) ↔ HF x := by
  have go (z : Fin 3 → F) (hz : HF z) : HF (reflectHalf z) := by
    constructor
    · intro i j e
      exact Fin.rev_injective (hz.1 (neg_inj.mp e))
    · change χ (-z 0 - -z 2) = 1
      rw [neg_sub_neg]
      exact hz.2
  exact ⟨fun h => by simpa only [show reflectHalf (reflectHalf x) = x from reflectHalf.left_inv x]
                        using go (reflectHalf x) h, go x⟩

theorem kSign_reflect (x : Fin 3 → F) : kSign (reflectHalf x) = hSign x := by
  change (χ (-x 0 - -x 1) : ℝ) = (χ (x 1-x 0) : ℝ)
  rw [neg_sub_neg]

theorem hSign_reflect (x : Fin 3 → F) : hSign (reflectHalf x) = kSign x := by
  change (χ (-x 1 - -x 2) : ℝ) = (χ (x 2-x 1) : ℝ)
  rw [neg_sub_neg]

/-- The reversed signed pair laws, covering Gram entries 12, 23, and 24. -/
theorem Enu_foldPair21 (W : (Fin 3 → F) → ℝ) (u : F → F → ℝ) :
    Enu (fun x => W (reflectHalf x) * u (x 2) (x 1)) =
      (∑ a, ∑ b, foldPair01 W a b * u (-a) (-b))/Hcard (F := F) := by
  rw [←Enu_foldPair01 W (fun a b => u (-a) (-b))]
  unfold Enu
  apply Fintype.sum_equiv reflectHalf
  intro x
  have hi : hfI (reflectHalf x) = hfI x := if_congr (HF_reflect x) rfl rfl
  change hfI x * (W (reflectHalf x) * u (x 2) (x 1)) / Hcard (F := F) =
      hfI (reflectHalf x) * (W (reflectHalf x) * u (- - x 2) (- - x 1)) / Hcard (F := F)
  rw [hi,neg_neg,neg_neg]

end Sarkozy.RecordInduction.VerifiedFold
