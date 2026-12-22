module

public import Supplement.SelectedSignedRemoved
public import Sarkozy.SignedEstimates.Row

/-! Row and column masses of the removed query on the physical fold halves. -/
@[expose] public section
namespace Sarkozy.RecordInduction.VerifiedFold.Pinned

open Finset Sarkozy.PrimeGram Sarkozy.SignedComponents Sarkozy.SignedEstimates
  Sarkozy.SignedDecompCrude

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
local notation "χ" => quadraticChar F
local notation "pF" => (Fintype.card F : ℝ)

/-- Nonnegative majorant for the absolute value of the signed two-query factor. -/
def major (t A D : ℝ) := 1+t+(1-t)*D+A+A*D

theorem major_bound (t : ℝ) (ht : 0 ≤ t) (_ht' : t ≤ 1) (a d : F) :
    |1 + (χ d : ℝ) + (1+t)*χ a + (1-t)*((χ a : ℝ)*χ d)| ≤ major t (χ a) (χ d) := by
  rcases chiR_cases a with h|h|h <;> rcases chiR_cases d with k|k|k <;>
    rw [h,k] <;> unfold major <;> rw [abs_le] <;> constructor <;> linarith

theorem major_nonneg (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) (a d : F) :
    0 ≤ major t (χ a) (χ d) := (abs_nonneg _).trans (major_bound t ht ht' a d)

theorem out_character (hR : ringChar F ≠ 2) {c a : F} (hne : c ≠ a) :
    (∑ z, if χ (z-c) = 1 then (χ (z-a):ℝ) else 0) ≤ 0 := by
  rw [sum_out,sumR_chi hR,sumR_chi_mul_ne hR hne]
  rcases chiR_cases (c-a) with h|h|h <;> rw [h] <;> norm_num

theorem out_const (hR : ringChar F ≠ 2) (c : F) (b : ℝ) :
    (∑ z, if χ (z-c) = 1 then b else 0) = (pF-1)/2*b := by
  rw [sum_out]
  simp only [sum_const, card_univ, nsmul_eq_mul, ← sum_mul, sumR_chi hR]
  ring

theorem out_linear (hR : ringChar F ≠ 2) {c a : F} (hne : c ≠ a) (b v : ℝ) (hv : 0 ≤ v) :
    (∑ z, if χ (z-c) = 1 then b+v*χ (z-a) else 0) ≤ (pF-1)/2*b := by
  have e (z : F) : (if χ (z-c)=1 then b+v*χ (z-a) else 0) =
      (if χ (z-c)=1 then b else 0) + v*(if χ (z-c)=1 then (χ (z-a):ℝ) else 0) := by
    split <;> simp_all
  simp only [e,sum_add_distrib,←mul_sum,out_const hR]
  have := mul_nonpos_of_nonneg_of_nonpos hv (out_character hR hne)
  linarith

private theorem nonneg_factor (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) (a : F) :
    0 ≤ 1+(1-t)*(χ a:ℝ) ∧ 1+(1-t)*(χ a:ℝ) ≤ 2-t := by
  rcases chiR_cases a with h|h|h <;> rw [h] <;> constructor <;> linarith

theorem kernel_bound (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) (x y : Fin 3 → F) :
    |Krq t x y| ≤ if y 0 = x 1 then
      (1+(1-t)*(χ (x 2-y 0):ℝ))*major t (χ (y 2-x 0)) (χ (y 1-x 0)) else 0 := by
  unfold Krq PrimeGram.chB PrimeGram.chA chD
  by_cases h : y 0 = x 1
  · rw [ite_eq_left (sub_eq_zero.mpr h),ite_eq_left h,one_mul,abs_mul,abs_of_nonneg (nonneg_factor t ht ht' _).1]
    exact mul_le_mul_of_nonneg_left (major_bound t ht ht' _ _) (nonneg_factor t ht ht' _).1
  · rw [ite_eq_right (sub_ne_zero.mpr h),ite_eq_right h,zero_mul,abs_zero]

theorem row_major_sum (hR : ringChar F ≠ 2) (t : ℝ) (a z : F) :
    (∑ w, major t (χ (z-a)) (χ (w-a))) = pF*(1+t+χ (z-a)) := by
  simp only [major,sum_add_distrib,←mul_sum,sumR_chi hR,sum_const,card_univ,nsmul_eq_mul]
  ring

theorem row_mass (hR : ringChar F ≠ 2) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    {x : Fin 3 → F} (hx : HF x) :
    (∑ y, if HF y then |Krq t x y| else 0) ≤ (2-t)*pF*((pF-1)/2*(1+t)) := by
  let c := x 1
  let a := x 0
  have hca : c ≠ a := (HF_ne hx).1.symm
  rw [sumHF]
  have hbound (u z : F) : (if χ (z-u)=1 then ∑ w, if w ≠ u ∧ w ≠ z then |Krq t x ![u,w,z]| else 0 else 0) ≤
      if u=c then (if χ (z-u)=1 then (2-t)*pF*(1+t+χ (z-a)) else 0) else 0 := by
    by_cases hz : χ (z-u)=1
    · simp only [hz,ite_true]
      by_cases hu : u=c
      · simp only [hu,ite_true]
        rw [mul_assoc,←row_major_sum hR, mul_sum]
        apply sum_le_sum
        intro w _
        have hk := kernel_bound t ht ht' x ![c,w,z]
        change |Krq t x ![c,w,z]| ≤ (if c=c then _ else 0) at hk
        rw [ite_eq_left rfl] at hk
        have hn := major_nonneg t ht ht' (z-a) (w-a)
        split
        · exact hk.trans (mul_le_mul_of_nonneg_right (nonneg_factor t ht ht' _).2 hn)
        · exact mul_nonneg (by linarith) hn
      · simp only [hu,ite_false]
        apply sum_nonpos
        intro w _
        split
        · have hk := kernel_bound t ht ht' x ![u,w,z]
          change |Krq t x ![u,w,z]| ≤ (if u=c then _ else 0) at hk
          simpa only [ite_eq_right hu] using hk
        · exact le_rfl
    · simp only [ite_eq_right hz,ite_self,le_refl]
  calc
    _ ≤ ∑ u : F, ∑ z : F, if u=c then (if χ (z-u)=1 then (2-t)*pF*(1+t+χ (z-a)) else 0) else 0 :=
      sum_le_sum fun u _ => sum_le_sum fun z _ => hbound u z
    _ = (2-t)*pF * ∑ z : F, if χ (z-c)=1 then 1+t+χ (z-a) else 0 := by
      rw [sum_comm, mul_sum]
      apply sum_congr rfl
      intro z _
      rw [sum_ite_eq',ite_eq_left (mem_univ c)]
      split <;> simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (by simpa using out_linear hR hca (1+t) 1 zero_le_one) (mul_nonneg (by linarith) (Nat.cast_nonneg _))

theorem col_major_sum (hR : ringChar F ≠ 2) (h3 : Fintype.card F % 4 = 3)
    {e f : F} (hef : e ≠ f) (t : ℝ) :
    (∑ a, major t (χ (f-a)) (χ (e-a))) = pF*(1+t)-1 := by
  simp only [major,chiR_swap h3 f,chiR_swap h3 e,neg_mul_neg,
    sum_add_distrib,←mul_sum,sum_neg_distrib,sumR_chi hR,sumR_chi_mul_ne hR hef.symm,
    sum_const,card_univ,nsmul_eq_mul]
  ring

theorem col_mass (hR : ringChar F ≠ 2) (h3 : Fintype.card F % 4 = 3)
    (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) {y : Fin 3 → F} (hy : HF y) :
    (∑ x, if HF x then |Krq t x y| else 0) ≤ (pF-1)/2*(pF*(1+t)-1) := by
  let c := y 0
  let M (a : F) := major t (χ (y 2-a)) (χ (y 1-a))
  have hM a : 0 ≤ M a := major_nonneg t ht ht' _ _
  rw [sumHF]
  have hbound (a z : F) : (∑ w, if w ≠ a ∧ w ≠ z then |Krq t ![a,w,z] y| else 0) ≤
      if c=a then 0 else (1+(1-t)*(χ (z-c):ℝ))*M a := by
    calc
      _ ≤ ∑ w : F, if w=c then (if c=a then 0 else (1+(1-t)*(χ (z-c):ℝ))*M a) else 0 := by
        apply sum_le_sum
        intro w _
        have hk := kernel_bound t ht ht' ![a,w,z] y
        change |Krq t ![a,w,z] y| ≤ (if c=w then (1+(1-t)*(χ (z-c):ℝ))*M a else 0) at hk
        by_cases hw : w=c
        · subst w
          simp only at hk ⊢
          by_cases ha : c=a
          · simp only [ha,ne_eq,not_true_eq_false,false_and,ite_false,ite_true,le_refl]
          · rw [ite_eq_right ha]
            split
            · exact hk
            · exact mul_nonneg (nonneg_factor t ht ht' _).1 (hM _)
        · rw [ite_eq_right hw]
          split
          · simpa only [ite_eq_right (Ne.symm hw)] using hk
          · exact le_rfl
      _ = _ := by simp only [sum_ite_eq',mem_univ,ite_true]

  calc
    _ ≤ ∑ a : F, ∑ z : F, if χ (z-a)=1 then
        (if c=a then 0 else (1+(1-t)*(χ (z-c):ℝ))*M a) else 0 := by
      apply sum_le_sum; intro a _
      apply sum_le_sum; intro z _
      split
      · exact hbound a z
      · exact le_rfl
    _ ≤ ∑ a : F, (pF-1)/2 * M a := by
      apply sum_le_sum
      intro a _
      by_cases ha : c=a
      · simp only [ite_eq_left ha,ite_self,sum_const_zero]
        have hp : (1:ℝ) ≤ pF := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card F)
        exact mul_nonneg (by linarith) (hM a)
      · simp only [ite_eq_right ha]
        have pull (z : F) : (if χ (z-a)=1 then (1+(1-t)*(χ (z-c):ℝ))*M a else 0) = (if χ (z-a)=1 then 1+(1-t)*(χ (z-c):ℝ) else 0)*M a := by split <;> simp
        simp only [pull,←sum_mul]
        exact mul_le_mul_of_nonneg_right (by simpa using out_linear hR (Ne.symm ha) 1 (1-t) (by linarith)) (hM a)
    _ = _ := by rw [←mul_sum]; exact congrArg _ (col_major_sum hR h3 (HF_ne hy).2.2 t)

end Sarkozy.RecordInduction.VerifiedFold.Pinned
