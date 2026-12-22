module

public import Supplement.SelectedMiddleCollisionMatrix
public import Sarkozy.MiddleRecords.ActualFeatures

/-! The physical diagonal entries of the five collision-feature Gram matrices. -/

@[expose] public section

namespace Sarkozy.RecordInduction.VerifiedFold

open Finset Sarkozy.PrimeGram Sarkozy.SignedComponents
open Sarkozy.SignedEstimates (HF_ne)

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
local notation "pF" => (Fintype.card F : ℝ)

private theorem hfI_sum : ∑ x, hfI (F := F) x = Hcard (F := F) := by
  unfold Hcard Hset hfI
  rw [Finset.card_filter]
  push_cast
  rfl

/-- Translation invariance makes every single physical coordinate exactly uniform. -/
theorem Enu_coordinate (hR : ringChar F ≠ 2) (h19 : 19 ≤ Fintype.card F)
    (j : Fin 3) (u : F → ℝ) :
    Enu (fun x => u (x j)) = (∑ v, u v)/pF := by
  let M := ∑ x, hfI x * u (x j)
  have hinv (t : F) : ∑ x, hfI x * u (x j+t) = M := by
    apply Fintype.sum_equiv (trans t)
    intro x
    have hh : hfI (trans t x) = hfI x := if_congr (HF_translate t x) rfl rfl
    rw [hh,trans_apply]
  have hs (x : Fin 3 → F) : ∑ t, u (x j+t) = ∑ v, u v :=
    Fintype.sum_equiv (Equiv.addLeft (x j)) _ _ (fun _ => rfl)
  have he : pF * M = Hcard (F := F) * ∑ v, u v := by
    calc _ = ∑ t : F, ∑ x, hfI x * u (x j+t) := by
              simp only [hinv,sum_const,card_univ,nsmul_eq_mul]
         _ = _ := by rw [sum_comm]; simp only [←mul_sum,hs,←sum_mul,hfI_sum]
  have hp : 0 < pF := Nat.cast_pos.mpr Fintype.card_pos
  have hH := PrimeGram.Hcard_pos (F := F) hR h19
  rw [Enu,←sum_div,div_eq_div_iff hH.ne' hp.ne']
  change M * pF = (∑ v, u v) * Hcard (F := F)
  linarith

private theorem featureWeight_sq (a : Fin 5) {x : Fin 3 → F} (hx : HF x) :
    (featureWeight x a)^2 = 1 := by
  obtain ⟨h01,_,h12⟩ := HF_ne hx
  fin_cases a
  · norm_num [featureWeight]
  · norm_num [featureWeight]
  · norm_num [featureWeight]
  · exact Sarkozy.MiddleRecords.chi_sq_one h12
  · exact Sarkozy.MiddleRecords.chi_sq_one h01

/-- All five diagonal Gram entries are identities for the uniform field input. -/
theorem physical_feature_isometry (hR : ringChar F ≠ 2) (h19 : 19 ≤ Fintype.card F)
    (a : Fin 5) (u : F → ℝ) :
    Enu (fun x => (featureWeight x a * u (x (featureCoord a)))^2) =
      (∑ v, u v^2)/pF := by
  rw [←Enu_coordinate hR h19 (featureCoord a) (fun v => u v^2)]
  unfold Enu
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : HF x
  · simp only [mul_pow,featureWeight_sq a hx,one_mul]
  · simp [hfI,hx]

end Sarkozy.RecordInduction.VerifiedFold
