module

public import Supplement.SelectedMiddleCollisionFreeEdges

/-! All free cross-character terms of the reference F21 collision, at their published norm. -/

@[expose] public section

namespace Sarkozy.RecordInduction.VerifiedFold

open Finset Sarkozy.PrimeGram Sarkozy.SignedComponents Sarkozy.SignedDecompCrude

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
local notation "pF" => (Fintype.card F : ℝ)

theorem collisionFreeCross_raw (hR : ringChar F ≠ 2) (h3 : Fintype.card F % 4 = 3) :
    rawFormBound (collisionFreeCross (F := F)) (12*(pF*√pF)+pF) := by
  let A (i j : Fin 3) (x y : Fin 3 → F) := hitPin x y i j * chA x y
  let B (i j : Fin 3) (x y : Fin 3 → F) := hitPin x y i j * chB x y
  let d := pF * √pF
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hA (i j : Fin 3) (hi : i ≠ 0) (hj : j ≠ 2) : rawFormBound (A i j) d :=
    raw_pinned_edge hR h3 i j 0 2 hi hj true
  have hB (i j : Fin 3) (hi : i ≠ 2) (hj : j ≠ 0) : rawFormBound (B i j) d :=
    raw_pinned_edge hR h3 i j 2 0 hi hj false
  have hk (x : Fin 3 → F) : |1+kSign x| ≤ 2 := (abs_add_le _ _).trans (by
    rw [abs_one,kSign]; linarith [abs_chi_le (F := F) (x 2-x 1)])
  have hh (x : Fin 3 → F) : |1+hSign x| ≤ 2 := (abs_add_le _ _).trans (by
    rw [abs_one,hSign]; linarith [abs_chi_le (F := F) (x 1-x 0)])
  have h01 := rawFormBound_right (hB 0 1 (by decide) (by decide)) hd (by norm_num) _ hk
  have h10 := rawFormBound_left (hA 1 0 (by decide) (by decide)) hd (by norm_num) _ hk
  have h12 := rawFormBound_left (hB 1 2 (by decide) (by decide)) hd (by norm_num) _ hh
  have h21 := rawFormBound_right (hA 2 1 (by decide) (by decide)) hd (by norm_num) _ hh
  have h11 := rawFormBound_add (rawFormBound_add (hA 1 1 (by decide) (by decide))
    (hB 1 1 (by decide) (by decide))) (raw_pinned_matching hR h3)
  have hp := rawFormBound_add h01 (rawFormBound_add (hB 0 2 (by decide) (by decide))
    (rawFormBound_add h10 (rawFormBound_add h11 (rawFormBound_add h12
    (rawFormBound_add (hA 2 0 (by decide) (by decide)) h21)))))
  convert hp using 1
  · funext x y
    simp [collisionFreeCross,Fin.sum_univ_three,freeCrossAt,A,B]
    ring
  · dsimp [d]; ring

/-- The twelve signed free edge contributions and the one free matching, on the physical half law. -/
theorem collisionFreeCross_sharp (hR : ringChar F ≠ 2) (h3 : Fintype.card F % 4 = 3)
    (h19 : 19 ≤ Fintype.card F) (f g : (Fin 3 → F) → ℝ) :
    |E2 collisionFreeCross f g| ≤
      (2*(12*(√pF)⁻¹+pF⁻¹)/((1-pF⁻¹)*(1-2*pF⁻¹))) * pF⁻¹ *
        (√(Enu (fun x => f x^2))*√(Enu (fun x => g x^2))) := by
  refine E2_of_l2 hR h19 _ (c := 12*(√pF)⁻¹+pF⁻¹) ?_ f g
  have hp : 0 < pF := Nat.cast_pos.mpr Fintype.card_pos
  have hs := Real.sq_sqrt hp.le
  have h0 := (Real.sqrt_pos.mpr hp).ne'
  have h : (12*(√pF)⁻¹+pF⁻¹)*pF^2 = 12*(pF*√pF)+pF := by
    field_simp
    nlinarith [congrArg (fun z => z*(12*pF)) hs]
  rw [h]
  exact collisionFreeCross_raw hR h3

end Sarkozy.RecordInduction.VerifiedFold
