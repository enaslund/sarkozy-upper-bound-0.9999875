module

public import Supplement.SelectedMiddleCollisionPairs
public import Sarkozy.PrimeGram.Sanity

/-! The physical two-label laws on mean-zero field functions reduce to a scalar identity
plus the Paley operator. -/

@[expose] public section

namespace Sarkozy.RecordInduction.VerifiedFold

open Finset Sarkozy.PrimeGram Sarkozy.SignedComponents Sarkozy.SignedEstimates Sarkozy.TraceMixing

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
local notation "pF" => (Fintype.card F : ℝ)
local notation "χ" => quadraticChar F

/-- Half-edge counts in the common normalization used for the four distinct pair laws. -/
noncomputable def collisionPairMass (A B : ℝ) (a b : F) : ℝ :=
  (A + B * (χ (b-a) : ℝ) - (if a = b then A else 0))/2

/-- Scalar and Paley coefficients A,B apply to any pair of distinct structural positions. -/
noncomputable def collisionPairForm (A B : ℝ) (u v : F → ℝ) : ℝ :=
  (∑ a, ∑ b, collisionPairMass A B a b * (u a * v b))/Hcard (F := F)

private theorem eq_pairMass {W : (Fin 3 → F) → ℝ} {A B : ℝ}
    (h : ∀ a b : F, foldPair01 W a b = if a = b then 0 else (A + B * (χ (b-a) : ℝ))/2)
    (u v : F → ℝ) : Enu (fun x => W x * (u (x 0) * v (x 1))) = collisionPairForm A B u v := by
  rw [Enu_foldPair01 W (fun a b => u a * v b)]
  unfold collisionPairForm
  congr 1
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [h]
  by_cases h : a = b
  · simp [collisionPairMass,h]
  · simp only [collisionPairMass,ite_eq_right h,sub_zero]

/-- The three possible first–middle pair laws in scalar/Paley normalization. -/
theorem physical_pair01_forms (hR : ringChar F ≠ 2) (h3 : Fintype.card F % 4 = 3)
    (u v : F → ℝ) :
    Enu (fun x => u (x 0) * v (x 1)) = collisionPairForm (pF-2) (-1) u v ∧
    Enu (fun x => kSign x * (u (x 0) * v (x 1))) = collisionPairForm (-1) 1 u v ∧
    Enu (fun x => hSign x * (u (x 0) * v (x 1))) = collisionPairForm (-1) (pF-2) u v := by
  refine ⟨?_,eq_pairMass ?_ u v,eq_pairMass ?_ u v⟩
  · simpa only [one_mul] using (eq_pairMass (W := fun _ => 1) (A := pF-2) (B := -1)
      (fun a b => by rw [foldPair01_one hR]; split_ifs <;> ring) u v)
  · intro a b; rw [foldPair01_k hR h3]; split_ifs <;> ring
  · intro a b; rw [foldPair01_h hR]; split_ifs <;> ring

/-- The endpoint pair law in scalar/Paley normalization. -/
theorem physical_pair02_form (u v : F → ℝ) :
    Enu (fun x => u (x 0) * v (x 2)) = collisionPairForm (pF-2) (pF-2) u v := by
  rw [Enu_foldPair02 (fun a b => u a * v b),collisionPairForm]
  congr 1
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  congr 1
  by_cases hab : a = b
  · simp [collisionPairMass,hab]
  · rcases quadraticChar_dichotomy (sub_ne_zero.mpr (Ne.symm hab)) with h | h
    · simp [collisionPairMass,h,hab]
    · simp [collisionPairMass,h,hab]

/-- Conditional action on mean-zero inputs, including the normalization by uniform half mass. -/
theorem collisionPairForm_paley (hR : ringChar F ≠ 2) (h19 : 19 ≤ Fintype.card F)
    (A B : ℝ) (u v : F → ℝ) (hv : ∑ b, v b = 0) :
    collisionPairForm A B u v =
      uip u (fun a => (-A * v a + B*pF * paleyOp v a)/((pF-1)*(pF-2))) := by
  have hp19 : (19:ℝ) ≤ pF := by exact_mod_cast h19
  have hp : pF ≠ 0 := by linarith
  have h1 : pF-1 ≠ 0 := by linarith
  have h2 : pF-2 ≠ 0 := by linarith
  have hr (a : F) : ∑ b, collisionPairMass A B a b * (u a * v b) =
      u a / 2 * (A * ∑ b, v b + B * ∑ b, (χ (b-a) : ℝ) * v b - A * v a) := by
    calc _ = ∑ b, (u a/2) * (A*v b + B*((χ (b-a) : ℝ)*v b) -
             A * (if a = b then v a else 0)) := by
             refine sum_congr rfl fun b _ => ?_
             by_cases he : a = b
             · subst b; simp [collisionPairMass]
             · simp only [collisionPairMass,ite_eq_right he,sub_zero,mul_zero]; ring
         _ = _ := by simp only [←mul_sum,sum_sub_distrib,sum_add_distrib,sum_ite_eq,mem_univ,ite_true]
  unfold collisionPairForm uip
  rw [Hcard_eq hR]
  simp only [hr,hv,mul_zero,zero_add,sum_div,mul_sum,paleyOp]
  refine sum_congr rfl fun a _ => ?_
  field_simp
  ring

/-- Exact scalar norm of the identity/Paley combination on a mean-zero input. -/
noncomputable def pairGramCost (p A B : ℝ) : ℝ :=
  √((-A/((p-1)*(p-2)))^2 + p⁻¹ * (B*p/((p-1)*(p-2)))^2)

theorem collisionPairForm_bound (hR : ringChar F ≠ 2) (h3 : Fintype.card F % 4 = 3)
    (h19 : 19 ≤ Fintype.card F) (A B : ℝ) (u v : F → ℝ) (hv : ∑ b, v b = 0) :
    |collisionPairForm A B u v| ≤ pairGramCost pF A B * (√(uip u u) * √(uip v v)) := by
  let α := -A/((pF-1)*(pF-2))
  let β := B*pF/((pF-1)*(pF-2))
  let w (x : F) := α*v x + β*paleyOp v x
  have he : collisionPairForm A B u v = uip u w := by
    rw [collisionPairForm_paley hR h19 _ _ _ _ hv]
    congr 1; funext x
    dsimp [w,α,β]; ring
  have hs (x : F) : (w x)^2 = α^2*(v x)^2 + 2*α*β*(v x*paleyOp v x) + β^2*(paleyOp v x)^2 := by
    dsimp [w]; ring
  have hnorm : uip w w = (α^2 + pF⁻¹*β^2) * uip v v := by
    unfold uip
    simp only [←sq,hs,sum_add_distrib,←mul_sum,Sarkozy.MiddleRecords.sum_mul_paleyOp_self h3 v,
      Sarkozy.MiddleRecords.sum_paleyOp_sq hR v hv,mul_zero,add_zero]
    ring
  have hcs := Real.abs_le_sqrt (uip_sq_le u w)
  rw [hnorm,Real.sqrt_mul (uip_self_nonneg u),Real.sqrt_mul (by positivity : 0 ≤ α^2+pF⁻¹*β^2)] at hcs
  rw [he]
  exact hcs.trans (le_of_eq (by change _ = √(α^2+pF⁻¹*β^2) * _; ring))

end Sarkozy.RecordInduction.VerifiedFold
