module

public import Supplement.SelectedMiddleCollisionDiagonal
public import Sarkozy.MiddleRecords.ActualFeaturesA3V0

/-! The three physical off-diagonal collision Gram entries whose two feature maps both
read the middle label. The half signs have expectations −1/(p−2), and their product
has expectation 1/(p−2). Translation makes each of these expectations independent of
the middle label. -/

@[expose] public section

namespace Sarkozy.RecordInduction.VerifiedFold

open Finset Sarkozy.PrimeGram Sarkozy.SignedComponents Sarkozy.SignedEstimates
open Sarkozy.MiddleRecords (sum_ne_ne sumR_chi_sub sum_chi_mixed)

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
local notation "pF" => (Fintype.card F : ℝ)

private theorem Enu_fixed_ends (hR : ringChar F ≠ 2) (h19 : 19 ≤ Fintype.card F)
    (K : (Fin 3 → F) → ℝ) {s : ℝ}
    (hs : ∀ c z : F, quadraticChar F (z-c) = 1 →
      ∑ w, (if w ≠ c ∧ w ≠ z then K ![c,w,z] else 0) = s) :
    Enu K = s/(pF-2) := by
  have he : ∀ x, hfI x * K x = if HF x then K x else 0 := fun x => by
    by_cases hx : HF x <;> simp [hfI,hx]
  have hrow (c : F) : (∑ z, if quadraticChar F (z-c) = 1 then
      ∑ w, (if w ≠ c ∧ w ≠ z then K ![c,w,z] else 0) else 0) = (pF-1)*s/2 := by
    rw [sum_ite_congr (G := fun _ => s) (fun z hz => hs c z hz),sum_out]
    simp only [sum_const,card_univ,nsmul_eq_mul,←sum_mul,sumR_chi hR]
    ring
  have hp19 : (19:ℝ) ≤ pF := by exact_mod_cast h19
  have hp : pF ≠ 0 := by linarith
  have hp1 : pF-1 ≠ 0 := by linarith
  have hp2 : pF-2 ≠ 0 := by linarith
  unfold Enu
  rw [←sum_div]
  simp only [he,sumHF,hrow,sum_const,card_univ,nsmul_eq_mul,Hcard_eq hR]
  field_simp

/-- Physical expectations of the two half signs and their product. -/
theorem half_sign_means (hR : ringChar F ≠ 2) (h3 : Fintype.card F % 4 = 3)
    (h19 : 19 ≤ Fintype.card F) :
    Enu (kSign (F := F)) = -1/(pF-2) ∧ Enu (hSign (F := F)) = -1/(pF-2) ∧
      Enu (fun x : Fin 3 → F => hSign x * kSign x) = 1/(pF-2) := by
  refine ⟨Enu_fixed_ends hR h19 _ ?_, Enu_fixed_ends hR h19 _ ?_, Enu_fixed_ends hR h19 _ ?_⟩
  · intro c z h; rw [sum_ne_ne (ne_of_chi_one h).symm]
    simp [kSign,h]
    exact sumR_chi_sub hR z
  · intro c z h; rw [sum_ne_ne (ne_of_chi_one h).symm]
    simp [hSign,h]
    exact sumR_chi hR c
  · intro c z h; rw [sum_ne_ne (ne_of_chi_one h).symm]
    simp [hSign,kSign]
    have hh := sum_chi_mixed hR h3 c z
    rw [ite_eq_right (ne_of_chi_one h).symm,mul_zero,sub_zero] at hh
    exact hh

/-- A physical translation-invariant weight is independent of any one coordinate. -/
theorem Enu_invariant_coordinate (K : (Fin 3 → F) → ℝ) (hK : ShiftInvariant K)
    (j : Fin 3) (u : F → ℝ) :
    Enu (fun x => K x * u (x j)) = Enu K * ((∑ v, u v)/pF) := by
  let M := ∑ x, (hfI x * K x) * u (x j)
  have hinv (t : F) : ∑ x, (hfI x * K x) * u (x j + t) = M := by
    apply Fintype.sum_equiv (trans t)
    intro x
    have hh : hfI (trans t x) = hfI x := if_congr (HF_translate t x) rfl rfl
    rw [hh,hK t x,trans_apply]
  have hs (x : Fin 3 → F) : ∑ t, u (x j+t) = ∑ v, u v :=
    Fintype.sum_equiv (Equiv.addLeft (x j)) _ _ (fun _ => rfl)
  have he : pF * M = (∑ x, hfI x * K x) * ∑ v, u v := by
    calc _ = ∑ t : F, ∑ x, (hfI x * K x) * u (x j+t) := by
              simp only [hinv,sum_const,card_univ,nsmul_eq_mul]
         _ = _ := by rw [sum_comm]; simp only [←mul_sum,hs,←sum_mul]
  have hp : pF ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold Enu
  simp only [←sum_div,←mul_assoc]
  rw [div_mul_div_comm,←he]
  change M / Hcard (F := F) = pF * M / (Hcard (F := F) * pF)
  rw [mul_comm pF M,mul_div_mul_right _ _ hp]

/-- Off-diagonal entries 13, 14, and 34 of the five-feature Gram for arbitrary middle-label
test functions. -/
theorem physical_same_coordinate_grams (hR : ringChar F ≠ 2) (h3 : Fintype.card F % 4 = 3)
    (h19 : 19 ≤ Fintype.card F) (u : F → ℝ) :
    Enu (fun x => kSign x * u (x 1)) = (-1/(pF-2)) * ((∑ v, u v)/pF) ∧
    Enu (fun x => hSign x * u (x 1)) = (-1/(pF-2)) * ((∑ v, u v)/pF) ∧
    Enu (fun x => (hSign x * kSign x) * u (x 1)) = (1/(pF-2)) * ((∑ v, u v)/pF) := by
  have hk : ShiftInvariant (kSign (F := F)) := fun t x => by simp [kSign,trans_apply]
  have hh : ShiftInvariant (hSign (F := F)) := fun t x => by simp [hSign,trans_apply]
  have hhk : ShiftInvariant (fun x : Fin 3 → F => hSign x * kSign x) := fun t x =>
    by simp only [hh t x,hk t x]
  obtain ⟨h1,h2,h3'⟩ := half_sign_means hR h3 h19
  rw [Enu_invariant_coordinate _ hk,Enu_invariant_coordinate _ hh,Enu_invariant_coordinate _ hhk,
    h1,h2,h3']
  exact ⟨rfl,rfl,rfl⟩

end Sarkozy.RecordInduction.VerifiedFold
