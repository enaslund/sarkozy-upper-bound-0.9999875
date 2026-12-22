module

public import Supplement.SelectedSignedPinnedSchur
public import Sarkozy.MiddleRecords.Mirror

/-! The symmetric part of the raw signed difference on the physical prime law. -/
@[expose] public section
namespace Sarkozy.RecordInduction.VerifiedFold.Symmetric

open Finset Sarkozy.SignedComponents Sarkozy.PrimeGram Sarkozy.SignedDecompCrude
  Sarkozy.MiddleRecords Sarkozy.SignedEstimates Sarkozy.SignedDecomp
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
local notation "pF" => (Fintype.card F : ℝ)

theorem raw_difference (t : ℝ) (x y : Fin 3 → F) :
    signedV t x y - Psi0 x y = PhiT t x y - Krq t x y + Crem x y := by
  rw [signedV_split,Psi0_split,PhiT_eq']
  unfold Kstar Knon chanKer
  unfold PrimeGram.chA PrimeGram.chB MiddleRecords.chA MiddleRecords.chB MiddleRecords.chC MiddleRecords.chD
    SignedDecompCrude.chC SignedDecompCrude.chD
  ring

theorem symmetric_phi (hR : ringChar F ≠ 2) (h3 : Fintype.card F%4=3) (h19 : 19 ≤ Fintype.card F)
    (t : ℝ) (f g : (Fin 3 → F) → ℝ) :
    |E2 (kSym (PhiT t)) f g| ≤
      (2*(1+t^2+(1-t)^2)/((1-pF⁻¹)*(1-2*pF⁻¹)))*pF⁻¹*
        (√(Enu (fun x => f x^2))*√(Enu (fun y => g y^2))) := by
  let a := 1+t^2+(1-t)^2
  have h0 : 0 ≤ a := by dsimp [a]; positivity
  have hgen (h : F → ℝ) := gen_sq_le hR h3 1 t (1-t) h
  have hgen' (h : F → ℝ) : (∑ u, ∑ v, (∑ s, gen 1 t (1-t) s u v*h s)^2) ≤
      a*pF^2 * ∑ s, h s^2 := by simpa only [one_pow,a] using hgen h
  have pair (x y : Fin 3 → F) : kSym (PhiT t) x y =
      -(gen 1 t (1-t) (y 0) (x 1) (x 2) * gen 1 t (1-t) (x 0) (y 1) (y 2)) := by
    rw [mirror_d_sym h3]
    change xt t x y*yt t x y = _
    rw [xt_rect,yt_rect h3]
    unfold rectStar gen
    ring
  have hraw (G H : (Fin 3 → F) → ℝ) :
      |∑ x, ∑ y, G x*kSym (PhiT t) x y*H y| ≤ a*pF^2*(√(∑ x, G x^2)*√(∑ y, H y^2)) := by
    have h := tensor_bound _ _ (mul_nonneg h0 (sq_nonneg _)) (mul_nonneg h0 (sq_nonneg _)) hgen' hgen' G H
    simp only [pair,mul_neg,neg_mul,sum_neg_distrib,abs_neg]
    rwa [Real.mul_self_sqrt (mul_nonneg h0 (sq_nonneg _))] at h
  exact E2_of_l2 hR h19 _ hraw f g

theorem transpose_form (K : Ker F) (f g : (Fin 3 → F) → ℝ) :
    E2 K g f = E2 (fun x y => K y x) f g := by
  unfold E2
  rw [sum_comm]
  apply sum_congr rfl; intro x _
  apply sum_congr rfl; intro y _
  ring

theorem mean_form (K : Ker F) (f g : (Fin 3 → F) → ℝ) :
    (E2 K f g + E2 K g f)/2 = E2 (kSym K) f g := by
  rw [transpose_form K f g]
  unfold E2
  simp only [kSym_apply,←sum_add_distrib,sum_div]
  apply sum_congr rfl; intro x _
  apply sum_congr rfl; intro y _
  ring

omit [Field F] [Fintype F] in
private theorem I_swap (x y : Fin 3 → F) : Icr y x = Icr x y := by
  unfold Icr
  have h : (∀ i j, y i ≠ x j) ↔ ∀ i j, x i ≠ y j :=
    ⟨fun h i j => (h j i).symm, fun h i j => (h j i).symm⟩
  by_cases ha : ∀ i j, y i ≠ x j
  · rw [ite_eq_left ha,ite_eq_left (h.mp ha)]
  · rw [ite_eq_right ha,ite_eq_right (fun hb => ha (h.mpr hb))]

private theorem Psi_swap (x y : Fin 3 → F) : Psi0 y x = Psi0 x y := by
  unfold Psi0 PrimeGram.chA PrimeGram.chB
  rw [I_swap]
  ring

private theorem Crem_swap (x y : Fin 3 → F) : Crem y x = Crem x y := by
  unfold Crem PrimeGram.chA PrimeGram.chB
  rw [I_swap]
  ring

theorem physical_difference (t : ℝ) (f g : (Fin 3 → F) → ℝ) :
    (E2 (signedV t) f g+E2 (signedV t) g f)/2-E2 Psi0 f g =
      E2 (kSym (PhiT t)) f g-(E2 (Krq t) f g+E2 (Krq t) g f)/2+E2 Crem f g := by
  rw [mean_form,mean_form]
  unfold E2
  simp only [←sum_sub_distrib,←sum_add_distrib]
  apply sum_congr rfl; intro x _
  apply sum_congr rfl; intro y _
  simp only [kSym_apply]
  have h := raw_difference t x y
  have h' := raw_difference t y x
  rw [Psi_swap,Crem_swap] at h'
  linear_combination (hfI x*hfI y*f x*g y/(2*Hcard (F := F)^2)) * (h+h')

end Sarkozy.RecordInduction.VerifiedFold.Symmetric
