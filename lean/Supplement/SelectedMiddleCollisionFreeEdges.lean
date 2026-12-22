module

public import Supplement.SelectedMiddleCollisionTensor

/-! On a fixed coincidence, a free Paley edge and the two-edge matching have respectively
raw norms at most p√p and p. The pointwise half factors have modulus at most two. -/

@[expose] public section

namespace Sarkozy.RecordInduction.VerifiedFold

open Finset Sarkozy.PrimeGram Sarkozy.SignedComponents

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
local notation "pF" => (Fintype.card F : ℝ)

private def tripleCoordinates (π : Equiv.Perm (Fin 3)) : (Fin 3 → F) ≃ F × F × F where
  toFun x := (x (π 0), x (π 1), x (π 2))
  invFun z i := ![z.1,z.2.1,z.2.2] (π.symm i)
  left_inv x := by
    funext i
    change ![x (π 0),x (π 1),x (π 2)] (π.symm i) = x i
    obtain ⟨j,rfl⟩ := π.surjective i
    rw [π.symm_apply_apply]
    fin_cases j <;> rfl
  right_inv := by rintro ⟨a,b,c⟩; simp

private theorem pinPerm (i j : Fin 3) (hij : i ≠ j) :
    ∃ π : Equiv.Perm (Fin 3), π 0 = i ∧ π 1 = j := by
  fin_cases i <;> fin_cases j
  all_goals try contradiction
  · exact ⟨Equiv.refl _,rfl,rfl⟩
  · exact ⟨Equiv.swap 1 2,by decide,by decide⟩
  · exact ⟨Equiv.swap 0 1,by decide,by decide⟩
  · exact ⟨(Equiv.swap 0 1).trans (Equiv.swap 0 2),by decide,by decide⟩
  · exact ⟨(Equiv.swap 0 1).trans (Equiv.swap 1 2),by decide,by decide⟩
  · exact ⟨Equiv.swap 0 2,by decide,by decide⟩

private def eqKernel (a b : F) : ℝ := if a = b then 1 else 0
noncomputable def edgeKernel (forward : Bool) (a b : F) : ℝ :=
  if forward then (quadraticChar F (b-a) : ℝ) else (quadraticChar F (a-b) : ℝ)

omit [Field F] in
private theorem square_eqKernel : squareKernelBound (eqKernel (F := F)) 1 := by
  intro f; simp [eqKernel,ite_mul]

omit [Field F] [DecidableEq F] in
private theorem square_one : squareKernelBound (fun _ _ : F => (1 : ℝ)) pF := by
  intro f
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : F => (1 : ℝ)) f
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at h ⊢
  calc _ ≤ pF * (pF * ∑ y, f y^2) := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
       _ = _ := by ring

private theorem square_edge (hR : ringChar F ≠ 2) (h3 : Fintype.card F % 4 = 3) (s : Bool) :
    squareKernelBound (edgeKernel (F := F) s) (√pF) := by
  intro f; rw [Real.sq_sqrt (Nat.cast_nonneg _)]
  cases s
  · exact paley_sq_le' hR h3 f
  · exact paley_sq_le hR h3 f

/-- A free edge at a single pin has unnormalized norm p√p, uniformly in the pinned positions. -/
theorem raw_pinned_edge (hR : ringChar F ≠ 2) (h3 : Fintype.card F % 4 = 3)
    (i j k l : Fin 3) (hik : i ≠ k) (hjl : j ≠ l) (s : Bool) :
    rawFormBound (fun x y : Fin 3 → F => hitPin x y i j * edgeKernel s (x k) (y l)) (pF * √pF) := by
  obtain ⟨π,hπ0,hπ1⟩ := pinPerm i k hik
  obtain ⟨σ,hσ0,hσ1⟩ := pinPerm j l hjl
  have ht := squareKernelBound_tensor (square_eqKernel (F := F))
    (squareKernelBound_tensor (square_edge hR h3 s) (square_one (F := F)))
  have he := rawFormBound_reindex (tripleCoordinates π) (tripleCoordinates σ)
    (squareKernelBound_form ht (by positivity))
  simpa only [tripleCoordinates,Equiv.coe_fn_mk,hπ0,hπ1,hσ0,hσ1,mul_one,one_mul,
    eqKernel,hitPin,mul_comm (√pF) pF] using he

/-- The two free Paley edges at the middle pin occupy disjoint coordinates. -/
theorem raw_pinned_matching (hR : ringChar F ≠ 2) (h3 : Fintype.card F % 4 = 3) :
    rawFormBound (fun x y : Fin 3 → F =>
      hitPin x y 1 1 * (chA x y * chB x y)) pF := by
  let π : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let σ : Equiv.Perm (Fin 3) := (Equiv.swap 0 1).trans (Equiv.swap 0 2)
  have ht := squareKernelBound_tensor (square_eqKernel (F := F))
    (squareKernelBound_tensor (square_edge hR h3 true) (square_edge hR h3 false))
  have he := rawFormBound_reindex (tripleCoordinates π) (tripleCoordinates σ)
    (squareKernelBound_form ht (by positivity))
  have p0 : π 0 = 1 := by decide
  have p1 : π 1 = 0 := by decide
  have p2 : π 2 = 2 := by decide
  have s0 : σ 0 = 1 := by decide
  have s1 : σ 1 = 2 := by decide
  have s2 : σ 2 = 0 := by decide
  simpa only [tripleCoordinates,Equiv.coe_fn_mk,p0,p1,p2,s0,s1,s2,eqKernel,hitPin,edgeKernel,
    Bool.true_eq,ite_true,Bool.false_eq_true,ite_false,chA,chB,one_mul,Real.mul_self_sqrt (Nat.cast_nonneg _)] using he

end Sarkozy.RecordInduction.VerifiedFold
