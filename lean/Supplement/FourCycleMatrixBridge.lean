module

public import Supplement.FourCycleModes
public import Supplement.FourCycleSplitTrace
public import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Twisted traces of the four-cycle matrix

The trace of the concrete matrix against the permutation representation counts
its entries along a projective transformation. For transformations fixing
infinity this becomes a sum over affine coordinates. In particular the split
conjugacy classes lead to the cubic in the torus estimate of §15.
-/

@[expose] public section

open Finset Matrix

namespace Sarkozy.DLK

open Sarkozy.Target Sarkozy.Characters

variable {p : ℕ} [Fact p.Prime]

/-- Simultaneous permutation of the entries of an ordered, distinct pair. -/
def projectivePairPerm (e : Equiv.Perm (Option (ZMod p))) : Equiv.Perm (distinctPairs p) where
  toFun x := ⟨(e x.val.1, e x.val.2),
    mem_filter.mpr ⟨mem_univ _, e.injective.ne (mem_filter.mp x.property).2⟩⟩
  invFun x := ⟨(e.symm x.val.1, e.symm x.val.2),
    mem_filter.mpr ⟨mem_univ _, e.symm.injective.ne (mem_filter.mp x.property).2⟩⟩
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp

/-- `Φ(g) = Tr(M Λ(g))`, defined using the permutation representation on the actual
ordered-pair index and the complexification of the actual real matrix. -/
noncomputable def fourCycleTwistedTrace (e : Equiv.Perm (Option (ZMod p))) : ℂ :=
  Matrix.trace ((fourCycleMat p).map Complex.ofReal *
    (Matrix.permMatrixHom (R := ℂ) (projectivePairPerm e)))

theorem fourCycleTwistedTrace_eq (e : Equiv.Perm (Option (ZMod p))) :
    fourCycleTwistedTrace e =
      ∑ x : distinctPairs p, (fourCycleMatrix p x.val (e x.val.1, e x.val.2) : ℂ) := by
  unfold fourCycleTwistedTrace Matrix.permMatrixHom
  change Matrix.trace (_ * (projectivePairPerm e).symm.toPEquiv.toMatrix) = _
  rw [PEquiv.mul_toMatrix_toPEquiv]
  simp [Matrix.trace, Matrix.diag, fourCycleMat, projectivePairPerm]

theorem fourCycleTwistedTrace_one :
    fourCycleTwistedTrace (Equiv.refl (Option (ZMod p))) = 0 := by
  rw [fourCycleTwistedTrace_eq]
  apply sum_eq_zero; intro x _
  have hw (v : ZMod p × ZMod p) : wedge v v = 0 := by unfold wedge; ring
  simp [-quadraticChar_apply, fourCycleMatrix, hw, quadraticChar_zero]

/-- For a permutation fixing infinity, pairs containing infinity contribute zero. -/
theorem fourCycleTwistedTrace_affine (e : Equiv.Perm (ZMod p)) :
    fourCycleTwistedTrace e.optionCongr =
      ∑ x : ZMod p, ∑ y : ZMod p, if x ≠ y then
        chiC p ((e x - x) * (e x - y) * (e y - x) * (e y - y)) else 0 := by
  rw [fourCycleTwistedTrace_eq]
  let f (z : Option (ZMod p) × Option (ZMod p)) :=
    (fourCycleMatrix p z (e.optionCongr z.1, e.optionCongr z.2) : ℂ)
  change ∑ x : distinctPairs p, f x.val = _
  rw [sum_coe_sort (distinctPairs p) f, distinctPairs, sum_filter, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_option]
  have hnone (a : Option (ZMod p)) : f (none, a) = 0 ∧ f (a, none) = 0 := by
    cases a <;> simp [-quadraticChar_apply, f, fourCycleMatrix, wedge, projRep, quadraticChar_zero]
  simp only [(hnone _).1, (hnone _).2, ite_self, sum_const_zero, zero_add]
  apply sum_congr rfl; intro x _
  apply sum_congr rfl; intro y _
  simp only [ne_eq, Option.some.injEq]
  split_ifs
  · rfl
  · change (fourCycleMatrix p (some x, some y) (some (e x), some (e y)) : ℂ) = _
    rw [fourCycleMatrix_some, mul_assoc ((e x-x)*(e x-y))]
    rfl

/-- Translation by one is the standard unipotent in the projective action. -/
def projectiveTranslation : Equiv.Perm (Option (ZMod p)) :=
  (Equiv.addRight (1 : ZMod p)).optionCongr

/-- Projective dilation by a unit is the diagonal class `h_a`. -/
def projectiveDilation (a : (ZMod p)ˣ) : Equiv.Perm (Option (ZMod p)) :=
  (a.mulLeft).optionCongr

private theorem chiC_sq (u : ZMod p) (hu : u ≠ 0) : chiC p (u^2) = 1 := by
  change (quadraticChar (ZMod p) (u^2) : ℂ) = 1
  rw [quadraticChar_sq_one' hu, Int.cast_one]

/-- Twisting the four-cycle matrix by a nonidentity split element gives the cubic
`Υ(a)`, with the missing diagonal contributing exactly one. -/
theorem fourCycleTwistedTrace_dilation (a : (ZMod p)ˣ) (ha : a ≠ 1) :
    fourCycleTwistedTrace (projectiveDilation a) =
      ((p : ℂ) - 1) * (splitUpsilon (a : ZMod p) - 1) := by
  classical
  let C (t : ZMod p) := chiC p (t * (a - t) * (a*t - 1))
  have ha' : (a : ZMod p) - 1 ≠ 0 := sub_ne_zero.mpr fun h => ha (Units.ext h)
  have h₁ : C 1 = 1 := by simpa only [C, mul_one, one_mul, ← sq] using chiC_sq _ ha'
  let U := ∑ t : ZMod p, C t
  have Udiag : (∑ t : ZMod p, if t ≠ 1 then C t else 0) = U - 1 := by
    have h (t : ZMod p) : (if t ≠ 1 then C t else 0) =
        C t - (if t = 1 then C t else 0) := by by_cases ht : t = 1 <;> simp [ht]
    simp [h, U, sum_sub_distrib, h₁]
  rw [projectiveDilation, fourCycleTwistedTrace_affine]
  let f (x y : ZMod p) := if x ≠ y then
      chiC p ((a*x-x) * (a*x-y) * (a*y-x) * (a*y-y)) else 0
  change (∑ x : ZMod p, ∑ y : ZMod p, f x y) = ((p : ℂ) - 1) * (U-1)
  have inner (x : ZMod p) : (∑ y : ZMod p, f x y) = if x = 0 then 0 else U - 1 := by
    by_cases hx : x = 0
    · simp only [hx, f, mul_zero, sub_self, zero_mul, MulChar.map_zero, ite_self, sum_const_zero,
        ite_true]
    rw [ite_eq_right hx, ← Udiag, ← (mulLeft_bijective₀ x hx).sum_comp (fun y => f x y)]
    apply sum_congr rfl; intro t _
    by_cases ht : t = 1
    · simp [f, ht]
    have hxt : x ≠ x*t := by
      intro he
      exact ht ((mul_left_cancel₀ hx ((mul_one x).trans he)).symm)
    simp only [f, ite_eq_left hxt, ite_eq_left ht, C]
    have hp' : (a*x-x) * (a*x-x*t) * (a*(x*t)-x) * (a*(x*t)-x*t) =
        ((a-1)*x^2)^2 * (t * (a-t) * (a*t-1)) := by ring
    rw [hp', map_mul, chiC_sq _ (mul_ne_zero ha' (pow_ne_zero _ hx)), one_mul]
  simp_rw [inner]
  rw [show (∑ x : ZMod p, if x = 0 then (0 : ℂ) else U-1) =
      (∑ _x : ZMod p, (U-1)) - (U-1) by
    have h (x : ZMod p) : (if x = 0 then 0 else U-1) =
        (U-1) - (if x = 0 then U-1 else 0) := by by_cases hx : x = 0 <;> simp [hx]
    simp [h, sum_sub_distrib]]
  simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  ring

-- Keep field subtraction and negation on the canonical finite-field instances.
attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent in
/-- The trace for the unipotent class is obtained from the two-root quadratic
character correlation after subtracting the diagonal. -/
theorem fourCycleTwistedTrace_translation (hp2 : p ≠ 2) :
    fourCycleTwistedTrace (projectiveTranslation (p := p)) =
      -(p : ℂ) * (1 + chiC p (-1)) := by
  classical
  have hchar : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  have hne : (1 : ZMod p) ≠ -1 := (Ring.neg_one_ne_one_of_char_ne_two hchar).symm
  let C (d : ZMod p) := chiC p (1-d^2)
  have full : (∑ d : ZMod p, C d) = -chiC p (-1) := by
    have hc := TraceMixing.sum_chi_mul_chi hchar (1 : ZMod p) (-1)
    rw [ite_eq_right hne, zero_sub] at hc
    have hc' : (∑ d : ZMod p, chiC p (d - 1) * chiC p (d - (-1))) = -1 := by
      change ∑ d : ZMod p, ((quadraticChar _ (d-1) : ℤ) : ℂ) *
        ((quadraticChar _ (d-(-1)) : ℤ) : ℂ) = -1
      exact_mod_cast hc
    calc
      _ = chiC p (-1) * ∑ d : ZMod p, chiC p (d-1) * chiC p (d-(-1)) := by
        rw [mul_sum]
        apply sum_congr rfl; intro d _
        rw [← map_mul, ← map_mul]
        apply congrArg (chiC p)
        ring
      _ = _ := by rw [hc']; ring
  have h0 : C 0 = 1 := by
    unfold C
    rw [show 1 - (0 : ZMod p)^2 = 1 by ring, map_one]
  have trunc : (∑ d : ZMod p, if d ≠ 0 then C d else 0) = -chiC p (-1) - 1 := by
    have h (d : ZMod p) : (if d ≠ 0 then C d else 0) = C d - (if d = 0 then C d else 0) := by
      by_cases hd : d = 0 <;> simp [hd]
    simp [h, sum_sub_distrib, full, h0]
  rw [projectiveTranslation, fourCycleTwistedTrace_affine]
  let f (x y : ZMod p) := if x ≠ y then
    chiC p ((x+1-x)*(x+1-y)*(y+1-x)*(y+1-y)) else 0
  change (∑ x : ZMod p, ∑ y : ZMod p, f x y) = _
  have inner (x : ZMod p) : (∑ y, f x y) = -chiC p (-1) - 1 := by
    rw [← trunc, ← (Equiv.subLeft x).bijective.sum_comp (fun y => f x y)]
    apply sum_congr rfl; intro d _
    by_cases hd : d = 0
    · subst d
      change (if x ≠ x-0 then _ else _) = _
      rw [sub_zero, ite_eq_right (not_ne_iff.mpr rfl), ite_eq_right (not_ne_iff.mpr rfl)]
    have hxd : x ≠ x-d := by intro h; apply hd; linear_combination h
    change (if x ≠ x-d then _ else _) = _
    rw [ite_eq_left hxd, ite_eq_left hd]
    apply congrArg (chiC p)
    change (x+1-x)*(x+1-(x-d))*(x-d+1-x)*(x-d+1-(x-d)) = 1-d^2
    ring
  simp only [inner, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  ring

/-- The weighted trace of the actual matrix on the unipotent and split classes equals
`S(μ)` with the class weights from §15. This is the numerator divided by `|PGL₂|`
in the principal-series trace formula. -/
theorem fourCycle_principal_trace (hp2 : p ≠ 2) {μ : (ZMod p)ˣ →* ℂˣ} (hμ : μ ≠ 1) :
    fourCycleTwistedTrace (projectiveTranslation (p := p)) / p +
      (1/2 : ℂ) * ∑ a ∈ (Finset.univ : Finset (ZMod p)ˣ).erase 1,
        ((μ a : ℂ) + (μ⁻¹ a : ℂ)) * (fourCycleTwistedTrace (projectiveDilation a) / ((p : ℂ)-1)) =
      splitTorusSum μ := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out (p := p.Prime)).ne_zero
  have hp' : (p : ℂ) - 1 ≠ 0 := by
    apply sub_ne_zero.mpr
    exact_mod_cast (Fact.out (p := p.Prime)).ne_one
  rw [fourCycleTwistedTrace_translation hp2]
  convert split_principal_class_sum hp2 hμ using 1
  congr 1
  · field_simp
  · congr 1
    apply sum_congr rfl; intro a ha
    rw [fourCycleTwistedTrace_dilation a (ne_of_mem_erase ha)]
    field_simp

end Sarkozy.DLK
