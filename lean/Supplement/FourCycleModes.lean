module

public import Sarkozy.DLK.Spectral
public import Sarkozy.TraceMixing.Paley

/-!
# The elementary modes of the four-cycle matrix

Section 15 computes the constant and both one-coordinate modes before bounding the
remaining spectrum. Work with the actual ordered distinct projective pairs and the
four-cycle matrix used in the statement of the power-saving theorem.
-/

@[expose] public section

open Finset Matrix WithLp
open scoped BigOperators

namespace Sarkozy.DLK

open Sarkozy.Target

variable {p : ℕ} [Fact p.Prime]

private abbrev Point (p : ℕ) := Option (ZMod p)

/-- Product of the two wedge characters belonging to one point of the column pair. -/
noncomputable def projectiveFeature (a b t : Option (ZMod p)) : ℤ :=
  quadraticChar (ZMod p) (wedge (projRep p t) (projRep p a)) *
  quadraticChar (ZMod p) (wedge (projRep p t) (projRep p b))

theorem fourCycleMatrix_factor (a b c d : Option (ZMod p)) :
    fourCycleMatrix p (a,b) (c,d) = projectiveFeature a b c * projectiveFeature a b d := by
  simp only [fourCycleMatrix, projectiveFeature, map_mul]

/-- The two distinct projective wedge columns are orthogonal, including their entry at infinity. -/
theorem sum_projectiveFeature (hp2 : p ≠ 2) {a b : Option (ZMod p)} (hab : a ≠ b) :
    ∑ t, projectiveFeature a b t = 0 := by
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  rw [Fintype.sum_option]
  cases a <;> cases b
  · exact (hab rfl).elim
  · rename_i b
    simp [-quadraticChar_apply, projectiveFeature, wedge, projRep, ← mul_sum, TraceMixing.sum_chi_shift hchar b]
    exact Or.inl (quadraticChar_zero)
  · rename_i a
    simp [-quadraticChar_apply, projectiveFeature, wedge, projRep, ← sum_mul, TraceMixing.sum_chi_shift hchar a]
    exact Or.inr (quadraticChar_zero)
  · rename_i a b
    have h := TraceMixing.sum_chi_mul_chi hchar a b
    simp only [ite_eq_right (show a ≠ b from fun e => hab (congrArg some e)), zero_sub] at h
    simp [-quadraticChar_apply, projectiveFeature, wedge, projRep, h]
    change (quadraticChar (ZMod p) ((1 : ZMod p) - 0)) * (quadraticChar (ZMod p) ((1 : ZMod p) - 0)) + -1 = 0
    have qone : quadraticChar (ZMod p) ((1 : ZMod p) - 0) = 1 :=
      (congrArg (quadraticChar (ZMod p)) (sub_zero (1 : ZMod p))).trans (map_one _)
    rw [qone]
    norm_num

private theorem projectiveWedge_zero_iff (t a : Point p) :
    wedge (projRep p t) (projRep p a) = 0 ↔ t = a := by
  cases t <;> cases a <;> simp [wedge, projRep, sub_eq_zero]
  exact neg_ne_zero.mpr (one_ne_zero : (1 : ZMod p) ≠ 0)

theorem projectiveFeature_sq (a b t : Option (ZMod p)) :
    projectiveFeature a b t ^ 2 = if t = a ∨ t = b then 0 else 1 := by
  classical
  by_cases ha : t = a
  · rw [projectiveFeature, (projectiveWedge_zero_iff t a).mpr ha, quadraticChar_zero]
    simp [ha]
  by_cases hb : t = b
  · rw [projectiveFeature, (projectiveWedge_zero_iff t b).mpr hb, quadraticChar_zero]
    simp [hb]
  rw [ite_eq_right (not_or_intro ha hb), projectiveFeature, mul_pow,
    quadraticChar_sq_one (mt (projectiveWedge_zero_iff t a).mp ha),
    quadraticChar_sq_one (mt (projectiveWedge_zero_iff t b).mp hb), mul_one]

private theorem sum_distinct_eq {P : Type*} [Fintype P] [DecidableEq P] (f : P → P → ℝ) :
    (∑ z ∈ (univ.filter (fun z : P × P => z.1 ≠ z.2)), f z.1 z.2) =
      (∑ a, ∑ b, f a b) - ∑ a, f a a := by
  rw [sum_filter, Fintype.sum_prod_type, ← sum_sub_distrib]
  apply sum_congr rfl
  intro a _
  have h (b : P) : (if a ≠ b then f a b else 0) = f a b - (if a = b then f a b else 0) := by
    by_cases e : a = b <;> simp [e]
  simp only [h, sum_sub_distrib, sum_ite_eq, mem_univ, ite_true]

/-- A function on one projective coordinate of an ordered distinct pair. -/
def firstLift (f : Option (ZMod p) → ℝ) (x : distinctPairs p) : ℝ := f x.val.1

def secondLift (f : Option (ZMod p) → ℝ) (x : distinctPairs p) : ℝ := f x.val.2

private theorem feature_sum_real (hp2 : p ≠ 2) (x : distinctPairs p) :
    ∑ t, (projectiveFeature x.val.1 x.val.2 t : ℝ) = 0 := by
  exact_mod_cast sum_projectiveFeature hp2 (mem_filter.mp x.property).2

private theorem feature_diagonal (x : distinctPairs p) (f : Point p → ℝ) :
    ∑ t, f t * (projectiveFeature x.val.1 x.val.2 t : ℝ) ^ 2 =
      ∑ t, f t - f x.val.1 - f x.val.2 := by
  classical
  have hab := (mem_filter.mp x.property).2
  have h (t : Point p) : f t * (projectiveFeature x.val.1 x.val.2 t : ℝ) ^ 2 =
      f t - (if t = x.val.1 then f t else 0) - (if t = x.val.2 then f t else 0) := by
    rw [← Int.cast_pow, projectiveFeature_sq]
    by_cases ha : t = x.val.1
    · simp [ha, hab]
    · by_cases hb : t = x.val.2
      · simp [hb, hab.symm]
      · simp [ha, hb]
  simp [h, sum_sub_distrib]

private theorem mulVec_lift (f g : Point p → ℝ) (x : distinctPairs p) :
    (fourCycleMat p *ᵥ (fun z => f z.val.1 * g z.val.2)) x =
      (∑ t, (projectiveFeature x.val.1 x.val.2 t : ℝ) * f t) *
      (∑ t, (projectiveFeature x.val.1 x.val.2 t : ℝ) * g t) -
      (∑ t, f t * g t) + f x.val.1 * g x.val.1 + f x.val.2 * g x.val.2 := by
  classical
  let k (t : Point p) : ℝ := projectiveFeature x.val.1 x.val.2 t
  change (∑ z : distinctPairs p, (fourCycleMatrix p x.val z.val : ℝ) * (f z.val.1 * g z.val.2)) = _
  simp_rw [show ∀ z : distinctPairs p, (fourCycleMatrix p x.val z.val : ℝ) * (f z.val.1 * g z.val.2) =
      (k z.val.1 * f z.val.1) * (k z.val.2 * g z.val.2) from fun z => by
        rw [fourCycleMatrix_factor x.val.1 x.val.2 z.val.1 z.val.2, Int.cast_mul]; dsimp [k]; ring]
  rw [sum_coe_sort (distinctPairs p) (fun z => (k z.1 * f z.1) * (k z.2 * g z.2))]
  have hd : (∑ i ∈ distinctPairs p, k i.1 * f i.1 * (k i.2 * g i.2)) = _ :=
    sum_distinct_eq (fun a b => (k a * f a) * (k b * g b))
  rw [hd]
  simp_rw [← mul_sum]
  rw [← sum_mul]
  have hdiag : ∀ t, k t * f t * (k t * g t) = (f t * g t) * (k t)^2 := by intro t; ring
  simp_rw [hdiag]
  rw [show (∑ t, (f t * g t) * (k t)^2) = _ from feature_diagonal x (fun t => f t * g t)]
  dsimp [k]
  ring

/-- The action on both coordinate lifts. The constant adjustment accounts for noncentered functions. -/
theorem fourCycleMat_lifts (hp2 : p ≠ 2) (f : Option (ZMod p) → ℝ) :
    fourCycleMat p *ᵥ firstLift f = firstLift f + secondLift f - (fun _ => ∑ t, f t) ∧
    fourCycleMat p *ᵥ secondLift f = firstLift f + secondLift f - (fun _ => ∑ t, f t) := by
  unfold firstLift secondLift
  constructor <;> funext x
  · have h := mulVec_lift f (fun _ => 1) x
    simpa [feature_sum_real hp2 x, sub_eq_add_neg,
      add_comm, add_left_comm, add_assoc] using h
  · have h := mulVec_lift (fun _ => 1) f x
    simpa [feature_sum_real hp2 x, sub_eq_add_neg,
      add_comm, add_left_comm, add_assoc] using h

/-- Constant functions have row eigenvalue `1 - p`. -/
theorem fourCycleMat_one (hp2 : p ≠ 2) :
    fourCycleMat p *ᵥ (1 : distinctPairs p → ℝ) = (1 - (p : ℝ)) • 1 := by
  have h := (fourCycleMat_lifts hp2 (fun _ => 1)).1
  change fourCycleMat p *ᵥ (1 : distinctPairs p → ℝ) = _ at h
  rw [h]
  ext x
  simp [firstLift, secondLift]

/-- The symmetric and antisymmetric lifts of a centered function have respective
eigenvalues two and zero. The action formulas also hold for the zero function. -/
theorem fourCycleMat_centered_lifts (hp2 : p ≠ 2) (f : Option (ZMod p) → ℝ)
    (hf : ∑ t, f t = 0) :
    fourCycleMat p *ᵥ (firstLift f + secondLift f) = (2 : ℝ) • (firstLift f + secondLift f) ∧
    fourCycleMat p *ᵥ (firstLift f - secondLift f) = 0 := by
  obtain ⟨h₁, h₂⟩ := fourCycleMat_lifts hp2 f
  rw [mulVec_add, mulVec_sub, h₁, h₂, hf]
  constructor <;> ext x <;> simp
  ring

/-- Swap the two distinct projective points indexing a row. -/
def swapPair (x : distinctPairs p) : distinctPairs p :=
  ⟨x.val.swap, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp x.property).2.symm⟩⟩

theorem fourCycleMat_swap_mulVec (v : distinctPairs p → ℝ) (x : distinctPairs p) :
    (fourCycleMat p *ᵥ v) (swapPair x) = (fourCycleMat p *ᵥ v) x := by
  apply sum_congr rfl
  intro z _
  dsimp [fourCycleMat, swapPair, fourCycleMatrix]
  congr 3
  ring

/-- Only the quadratic bound on symmetric functions whose sums over each first
coordinate vanish. Symmetry gives the same vanishing for the second coordinate. -/
def FourCycleResidual : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ v : distinctPairs p → ℝ,
    (∀ x, v (swapPair x) = v x) →
    (∀ a : Option (ZMod p), (∑ x : distinctPairs p, if x.val.1 = a then v x else 0) = 0) →
    |v ⬝ᵥ (fourCycleMat p *ᵥ v)| ≤ 2 * (p : ℝ) * (v ⬝ᵥ v)

private theorem transpose_fourCycle (p : ℕ) [Fact p.Prime] :
    (fourCycleMat p)ᵀ = fourCycleMat p := by
  ext x z
  change (fourCycleMatrix p z.val x.val : ℝ) = _
  rw [fourCycleMatrix_symm]
  rfl

private theorem eigen_test {v : distinctPairs p → ℝ} {μ : ℝ}
    (he : fourCycleMat p *ᵥ v = μ • v) (u : distinctPairs p → ℝ) :
    v ⬝ᵥ (fourCycleMat p *ᵥ u) = μ * (v ⬝ᵥ u) := by
  have h := dotProduct_transpose_mulVec (fourCycleMat p) v u
  rwa [transpose_fourCycle, he, dotProduct_smul, smul_eq_mul, dotProduct_comm u v] at h

/-- The full four-cycle bound is equivalent to its restriction to symmetric,
zero-marginal pair functions. This uses no hypothesis on character sums beyond
the elementary quadratic-character identities for an odd prime. -/
theorem fourCycle_iff_residual : Target.FourCycle ↔ FourCycleResidual := by
  classical
  constructor
  · intro h p _ hp2 v _ _
    exact (quadForm_fourCycle_iff p).mp (h p hp2) v
  intro hr
  apply fourCycle_iff_spectral.mpr
  intro p hp hp2 μ hμ
  have hHerm := fourCycleMat_isHermitian (p := p)
  rw [hHerm.spectrum_real_eq_range_eigenvalues] at hμ
  obtain ⟨i, rfl⟩ := hμ
  let μ := hHerm.eigenvalues i
  let v : distinctPairs p → ℝ := ⇑(hHerm.eigenvectorBasis i)
  have he : fourCycleMat p *ᵥ v = μ • v := hHerm.mulVec_eigenvectorBasis i
  have hv : v ≠ 0 := (ofLp_eq_zero 2).ne.2 (hHerm.eigenvectorBasis.orthonormal.ne_zero i)
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.out.one_le
  change |μ| ≤ 2 * (p : ℝ)
  by_contra! hlarge
  have hμ0 : μ ≠ 0 := by intro h; simp [h] at hlarge; linarith
  have hμ2 : μ ≠ 2 := by intro h; rw [h, abs_of_nonneg (by norm_num)] at hlarge; linarith
  have hμc : μ ≠ 1 - (p : ℝ) := by
    intro h
    rw [h, abs_of_nonpos (by linarith)] at hlarge
    linarith
  have hconst : v ⬝ᵥ (1 : distinctPairs p → ℝ) = 0 := by
    have h := eigen_test he 1
    rw [fourCycleMat_one hp2, dotProduct_smul, smul_eq_mul] at h
    exact (mul_eq_zero.mp (show (μ - (1 - (p : ℝ))) * (v ⬝ᵥ 1) = 0 by linarith)).resolve_left
      (sub_ne_zero.mpr hμc)
  have hcoord (f : Option (ZMod p) → ℝ) : v ⬝ᵥ firstLift f = 0 := by
    obtain ⟨h₁, h₂⟩ := fourCycleMat_lifts hp2 f
    have h₃ := eigen_test he (firstLift f)
    have h₄ := eigen_test he (secondLift f)
    rw [h₁] at h₃
    rw [h₂] at h₄
    have hconstant : (fun _ : distinctPairs p => ∑ t, f t) = (∑ t, f t) • 1 := by ext; simp
    rw [hconstant, dotProduct_sub, dotProduct_add, dotProduct_smul, hconst, smul_eq_mul,
      mul_zero, sub_zero] at h₃ h₄
    have hEq : v ⬝ᵥ firstLift f = v ⬝ᵥ secondLift f :=
      mul_left_cancel₀ hμ0 (h₃.symm.trans h₄)
    rw [← hEq] at h₃
    exact (mul_eq_zero.mp (show (μ - 2) * (v ⬝ᵥ firstLift f) = 0 by linarith)).resolve_left
      (sub_ne_zero.mpr hμ2)
  have hsym (x : distinctPairs p) : v (swapPair x) = v x := by
    have h := fourCycleMat_swap_mulVec v x
    rw [he] at h
    exact mul_left_cancel₀ hμ0 h
  have hrow (a : Option (ZMod p)) : (∑ x : distinctPairs p, if x.val.1 = a then v x else 0) = 0 := by
    simpa [dotProduct, firstLift, mul_ite] using hcoord (fun t => if t = a then 1 else 0)
  have h := hr p hp2 v hsym hrow
  have hvpos : 0 < v ⬝ᵥ v := lt_of_le_of_ne (sum_nonneg (fun x _ => mul_self_nonneg (v x)))
    (Ne.symm (mt dotProduct_self_eq_zero.mp hv))
  rw [he, dotProduct_smul, smul_eq_mul, abs_mul, abs_of_pos hvpos] at h
  exact (not_lt_of_ge (le_of_mul_le_mul_right h hvpos)) hlarge

end Sarkozy.DLK
