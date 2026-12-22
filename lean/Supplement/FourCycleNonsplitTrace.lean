module

public import Supplement.FourCycleMatrixBridge
public import Supplement.FourCycleTorusTraceTwo

/-!
# The nonsplit twisted trace of the four-cycle matrix

In norm-one coordinates the projective cross-ratio of the points `u, v, su, sv`
is `(tr(s)-2)/(tr(s)-tr(v/u))`, including collisions under totalized division.
This turns the trace of the actual matrix into the nonsplit trace-character sum.
-/

@[expose] public section

namespace Sarkozy.DLK

open Sarkozy.Target Sarkozy.Characters Finset

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Fintype K] [Algebra (ZMod p) K]

local notation "U" => NormOneTorus (ZMod p) K
local notation "ι" => algebraMap (ZMod p) K
local notation "P" => Option (ZMod p)

private def projCR (a b c d : P) : ZMod p :=
  (wedge (projRep p c) (projRep p a) * wedge (projRep p d) (projRep p b)) /
  (wedge (projRep p c) (projRep p b) * wedge (projRep p d) (projRep p a))

private theorem quadraticChar_div_prod (x y : ZMod p) :
    chiC p (x * y) = chiC p (x/y) := by
  by_cases hy : y = 0
  · rw [hy, mul_zero, div_zero]
  have hsq : chiC p (y^2) = 1 := by
    change ((quadraticChar (ZMod p) (y^2) : ℤ) : ℂ) = 1
    rw [quadraticChar_sq_one' hy, Int.cast_one]
  rw [show x*y = y^2*(x/y) by field_simp, map_mul, hsq, one_mul]

private theorem fourCycleMatrix_eq_crossRatio (a b c d : P) :
    (fourCycleMatrix p (a,b) (c,d) : ℂ) = chiC p (projCR a b c d) := by
  unfold projCR
  rw [← quadraticChar_div_prod]
  change chiC p _ = chiC p _
  apply congrArg (chiC p)
  dsimp
  ring

/-- Nonsplit torus coordinates on the projective line. -/
noncomputable def normOneLineEquiv (h₂ : Module.finrank (ZMod p) K = 2)
    (α : K) (ha : FiniteField.frobeniusAlgHom (ZMod p) K α ≠ α) : P ≃ U :=
  Equiv.ofBijective _ (normOneParam_bijective h₂ ha)

/-- Projective permutation given by multiplication by `s` in norm-one coordinates. -/
noncomputable def normOneProjectivePerm (h₂ : Module.finrank (ZMod p) K = 2)
    (α : K) (ha : FiniteField.frobeniusAlgHom (ZMod p) K α ≠ α) (s : U) : Equiv.Perm P :=
  let e := normOneLineEquiv h₂ α ha
  (e.trans (Equiv.mulLeft s)).trans e.symm

/-- Extension-field representatives of projective points in the basis `1, α`. -/
def normOneProjectiveRep (α : K) (ha : FiniteField.frobeniusAlgHom (ZMod p) K α ≠ α) :
    P → Kˣ
  | none => 1
  | some m => Units.mk0 _ (normOne_affine_ne_zero ha m)

private theorem torusCoord_rep (h₂ : Module.finrank (ZMod p) K = 2) (α : K)
    (ha : FiniteField.frobeniusAlgHom (ZMod p) K α ≠ α) (a : P) :
    frobeniusRatio h₂ (normOneProjectiveRep α ha a) = normOneLineEquiv h₂ α ha a := by
  cases a with
  | none => exact map_one _
  | some m => rfl

/-- The transported permutation is induced by the linear action of multiplication
by `ξ` on the quadratic field. Its representative differs from `ξ z` exactly
by a base-field scalar. The convention here uses `Frob(ξ)/ξ` as torus parameter. -/
theorem normOneProjectivePerm_of_field_mul (h₂ : Module.finrank (ZMod p) K = 2) (α : K)
    (ha : FiniteField.frobeniusAlgHom (ZMod p) K α ≠ α) (ξ : Kˣ) (a : P) :
    ∃ c : (ZMod p)ˣ, ξ * normOneProjectiveRep α ha a =
      Units.map (algebraMap (ZMod p) K).toMonoidHom c *
        normOneProjectiveRep α ha (normOneProjectivePerm h₂ α ha (frobeniusRatio h₂ ξ) a) := by
  let g := normOneProjectivePerm h₂ α ha (frobeniusRatio h₂ ξ)
  let e := normOneLineEquiv h₂ α ha
  have shift : e (g a) = frobeniusRatio h₂ ξ * e a := e.apply_symm_apply _
  have he : frobeniusRatio h₂ ((ξ * normOneProjectiveRep α ha a) / normOneProjectiveRep α ha (g a)) = 1 := by
    rw [map_div, map_mul, torusCoord_rep, torusCoord_rep]
    change (frobeniusRatio h₂ ξ * e a) / (e (g a)) = 1
    rw [shift, div_self']
  obtain ⟨c,hc⟩ := (frobeniusRatio_eq_one_iff h₂ _).mp he
  exact ⟨c, (eq_div_iff_mul_eq'.mp hc).symm⟩

private def lineDen (α : K) : P → K
  | none => 1
  | some m => ι m + α

private theorem normOne_crossRatio (h₂ : Module.finrank (ZMod p) K = 2) (α : K)
    (ha : FiniteField.frobeniusAlgHom (ZMod p) K α ≠ α) (a b c d : P) :
    let e (t : P) : K := (normOneLineEquiv h₂ α ha t).val
    ι (projCR a b c d) = ((e c - e a) * (e d - e b)) / ((e c - e b) * (e d - e a)) := by
  let e (t : P) : K := (normOneLineEquiv h₂ α ha t).val
  let β := FiniteField.frobeniusAlgHom (ZMod p) K α
  let D := lineDen (p := p) α
  have hD (t : P) : D t ≠ 0 := by
    cases t with
    | none => exact one_ne_zero
    | some m => exact normOne_affine_ne_zero ha m
  have hδ : α-β ≠ 0 := sub_ne_zero.mpr ha.symm
  have coord (t : P) : e t = lineDen β t / D t := by
    cases t with
    | none => change (1 : K) = 1/1; simp
    | some t => exact normOneParam_some_val h₂ ha t
  have det (t x : P) : lineDen β t * D x - lineDen β x * D t =
      (α - β) * ι (wedge (projRep p t) (projRep p x)) := by
    cases t <;> cases x <;> simp [D, lineDen, wedge, projRep]
    ring
  have hwed (t x : P) : ι (wedge (projRep p t) (projRep p x)) =
      (e t - e x) * D t * D x / (α-β) := by
    rw [coord, coord, eq_div_iff hδ]
    field_simp [hD]
    linear_combination -(det t x)
  change ι (projCR a b c d) = ((e c - e a) * (e d - e b)) / ((e c - e b) * (e d - e a))
  rw [projCR, map_div₀, map_mul, map_mul]
  simp only [hwed]
  by_cases hcb : e c - e b = 0
  · simp [hcb]
  by_cases hda : e d - e a = 0
  · simp [hda]
  field_simp [hD, hδ, hcb, hda]

private theorem ratio_trace_eq {k : Type*} [Field k] (s u v : k) (hs : s ≠ 0)
    (hu : u ≠ 0) (hv : v ≠ 0) :
    ((s*u-u)*(s*v-v)) / ((s*u-v)*(s*v-u)) =
      (s+s⁻¹-2) / (s+s⁻¹-(v/u+(v/u)⁻¹)) := by
  have top : (s*u-u)*(s*v-v) = s*u*v*(s+s⁻¹-2) := by field_simp; ring
  have bottom : (s*u-v)*(s*v-u) = s*u*v*(s+s⁻¹-(v/u+(v/u)⁻¹)) := by
    field_simp
    ring
  rw [top, bottom, mul_div_mul_left _ _ (mul_ne_zero (mul_ne_zero hs hu) hv)]

/-- The matrix entry for a norm-one translation, on arbitrary (possibly colliding)
projective points. Its two factors are genuine characters of base-field traces. -/
theorem fourCycleMatrix_normOne_projective (h₂ : Module.finrank (ZMod p) K = 2)
    (α : K) (ha : FiniteField.frobeniusAlgHom (ZMod p) K α ≠ α) (s : U) (a b : P) :
    let e := normOneLineEquiv h₂ α ha
    let g := normOneProjectivePerm h₂ α ha s
    (fourCycleMatrix p (a,b) (g a, g b) : ℂ) =
      chiC p (Algebra.trace (ZMod p) K (s.val : K) - 2) *
      chiC p (Algebra.trace (ZMod p) K (s.val : K) -
        Algebra.trace (ZMod p) K (((e b / e a).val) : K)) := by
  let e := normOneLineEquiv h₂ α ha
  let g := normOneProjectivePerm h₂ α ha s
  have shift (a : P) : e (g a) = s * e a := e.apply_symm_apply _
  have hcr : projCR a b (g a) (g b) = (Algebra.trace (ZMod p) K (s.val : K) - 2) /
      (Algebra.trace (ZMod p) K (s.val : K) - Algebra.trace (ZMod p) K ((e b / e a).val : K)) := by
    apply (algebraMap (ZMod p) K).injective
    rw [normOne_crossRatio h₂ α ha, map_div₀, map_sub, map_sub, map_ofNat,
      normOne_algebraMap_trace h₂, normOne_algebraMap_trace h₂]
    change _ = (↑(s.val) + (s.val : K)⁻¹ - 2) / _
    simp only [show normOneLineEquiv h₂ α ha = e from rfl, shift,
      Subgroup.coe_mul, Subgroup.coe_div, Units.val_mul, Units.val_div_eq_div_val]
    exact ratio_trace_eq _ _ _ s.val.ne_zero (e a).val.ne_zero (e b).val.ne_zero
  change (fourCycleMatrix p (a,b) (g a, g b) : ℂ) = _
  rw [fourCycleMatrix_eq_crossRatio, hcr, ← quadraticChar_div_prod, map_mul]

attribute [local instance] torusFintype
open scoped Classical

omit [Fintype K] [Algebra (ZMod p) K] in
/-- Every nonidentity value of the relative coordinate `e(b)/e(a)` occurs once for
each possible first point of an ordered, distinct pair. -/
private theorem sum_relative_coord (e : P ≃ U) (f : U → ℂ) :
    (∑ x : distinctPairs p, f (e x.val.2 / e x.val.1)) =
      ((p : ℂ)+1) * ∑ t ∈ (Finset.univ : Finset U).erase 1, f t := by
  classical
  rw [sum_coe_sort (distinctPairs p) (fun x => f (e x.2 / e x.1)), distinctPairs, sum_filter,
    Fintype.sum_prod_type]
  have inner (a : P) : (∑ b : P, if a ≠ b then f (e b / e a) else 0) =
      ∑ t ∈ (Finset.univ : Finset U).erase 1, f t := by
    let σ : P ≃ U := e.trans (Equiv.divRight (e a))
    have hσ (b : P) : σ b = e b / e a := rfl
    calc
      _ = ∑ b : P, (if σ b = 1 then 0 else f (σ b)) := by
        apply sum_congr rfl; intro b _
        simp only [hσ, div_eq_one, e.injective.eq_iff]
        by_cases h : a = b <;> simp [h, Ne.symm]
      _ = ∑ t : U, (if t = 1 then 0 else f t) :=
        σ.bijective.sum_comp (fun t => if t = 1 then 0 else f t)
      _ = _ := by
        have h (t : U) : (if t = 1 then 0 else f t) = (if t ≠ 1 then f t else 0) := by
          by_cases ht : t = 1 <;> simp [ht]
        simp_rw [h]
        rw [← sum_filter]; congr 1; ext t; simp
  simp only [inner, sum_const, card_univ, Fintype.card_option, ZMod.card,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

/-- The matrix trace on the nonsplit torus. The factor at the front is the
quadratic character at the trace minus two, before its evaluation as `-η(s)`. -/
theorem fourCycleTwistedTrace_normOne (h₂ : Module.finrank (ZMod p) K = 2) (α : K)
    (ha : FiniteField.frobeniusAlgHom (ZMod p) K α ≠ α) (s : U) :
    fourCycleTwistedTrace (normOneProjectivePerm h₂ α ha s) =
      (p+1 : ℂ) * chiC p (Algebra.trace (ZMod p) K (s.val : K) - 2) *
        ∑ t ∈ (Finset.univ : Finset U).erase 1,
          chiC p (Algebra.trace (ZMod p) K (s.val : K) - Algebra.trace (ZMod p) K (t.val : K)) := by
  rw [fourCycleTwistedTrace_eq]
  simp_rw [fourCycleMatrix_normOne_projective h₂ α ha s, ← mul_sum]
  rw [sum_relative_coord (normOneLineEquiv h₂ α ha) (fun t =>
    chiC p (Algebra.trace (ZMod p) K (s.val : K) - Algebra.trace (ZMod p) K (t.val : K)))]
  ring

/-- Lemma `lem:dl:Phi`(iii) for the actual permutation trace on nonidentity classes. -/
theorem fourCycleTwistedTrace_nonsplit [CharP K p] (hp2 : p ≠ 2)
    (h₂ : Module.finrank (ZMod p) K = 2) (α : K)
    (ha : FiniteField.frobeniusAlgHom (ZMod p) K α ≠ α) {s : U} (hs : s ≠ 1) :
    fourCycleTwistedTrace (normOneProjectivePerm h₂ α ha s) =
      -(p+1 : ℂ) * (normOneParity hp2 s : ℂ) *
        ∑ t ∈ (Finset.univ : Finset U).erase 1,
          chiC p (Algebra.trace (ZMod p) K (s.val : K) - Algebra.trace (ZMod p) K (t.val : K)) := by
  rw [fourCycleTwistedTrace_normOne, chiC_normOne_trace_sub_two hp2 h₂ hs]
  ring

/-- The cuspidal character-weighted traces of the concrete matrix sum to the
previously evaluated nonsplit character sum. -/
theorem fourCycle_cuspidal_trace [CharP K p] (hp2 : p ≠ 2)
    (h₂ : Module.finrank (ZMod p) K = 2) (α : K)
    (ha : FiniteField.frobeniusAlgHom (ZMod p) K α ≠ α) {ν : U →* ℂˣ} (hν : ν ≠ 1) :
    -fourCycleTwistedTrace (projectiveTranslation (p := p)) / p - (1/2 : ℂ) *
      ∑ s ∈ (Finset.univ : Finset U).erase 1,
        ((ν s : ℂ) + (ν⁻¹ s : ℂ)) * (fourCycleTwistedTrace (normOneProjectivePerm h₂ α ha s) / (p+1)) =
      normOneTraceSum (chiC p) (ν * normOneParity hp2) := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out (p := p.Prime)).ne_zero
  have hp' : (p : ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero p
  rw [fourCycleTwistedTrace_translation hp2, ← normOne_cuspidal_class_sum hp2 h₂ hν]
  have sumEq : (∑ s ∈ (Finset.univ : Finset U).erase 1,
      ((ν s : ℂ) + (ν⁻¹ s : ℂ)) * (fourCycleTwistedTrace (normOneProjectivePerm h₂ α ha s) / (p+1))) =
      - ∑ s ∈ (Finset.univ : Finset U).erase 1, ((ν s : ℂ)+(ν⁻¹ s : ℂ)) * (normOneParity hp2 s : ℂ) *
        ∑ t ∈ (Finset.univ : Finset U).erase 1, chiC p
          (Algebra.trace (ZMod p) K (s.val : K) - Algebra.trace (ZMod p) K (t.val : K)) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl; intro s hs
    rw [fourCycleTwistedTrace_nonsplit hp2 h₂ α ha (ne_of_mem_erase hs)]
    field_simp
  rw [sumEq]
  field_simp
  ring

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent in
/-- The class weights for the sign twist of the Steinberg representation combine
the split and nonsplit matrix traces into the average of the two character sums. -/
theorem fourCycle_twisted_steinberg_trace [CharP K p] (hp2 : p ≠ 2)
    (h₂ : Module.finrank (ZMod p) K = 2) (α : K)
    (ha : FiniteField.frobeniusAlgHom (ZMod p) K α ≠ α) :
    (1/2 : ℂ) * (
      (∑ a ∈ (Finset.univ : Finset (ZMod p)ˣ).erase 1,
        chiC p (a : ZMod p) * (fourCycleTwistedTrace (projectiveDilation a) / ((p : ℂ)-1))) -
      ∑ s ∈ (Finset.univ : Finset U).erase 1,
        (normOneParity hp2 s : ℂ) * (fourCycleTwistedTrace (normOneProjectivePerm h₂ α ha s) / (p+1))) =
      (1/2 : ℂ) * (splitTorusSum (MulChar.equivToUnitHom (chiC p)) + normOneTraceSum (K := K) (chiC p) 1) := by
  have hp' : (p : ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (Fact.out (p := p.Prime)).ne_one)
  have hp'' : (p : ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero p
  have hχ : chiC p ≠ 1 := by
    apply (MulChar.ringHomComp_ne_one_iff (RingHom.injective_int (Int.castRingHom ℂ))).mpr
    apply quadraticChar_ne_one
    rwa [ZMod.ringChar_zmod_n]
  let μ := MulChar.equivToUnitHom (chiC p)
  have hμ : μ ≠ 1 := by
    intro h
    apply hχ
    apply MulChar.ext
    intro a
    simpa only [μ, MulChar.coe_equivToUnitHom, MonoidHom.one_apply, Units.val_one,
      MulChar.one_apply a.isUnit] using congrArg Units.val (DFunLike.congr_fun h a)
  let η := normOneParity (K := K) hp2
  have hη (s : U) : (η s : ℂ) * (η s : ℂ) = 1 := by
    have e : (η⁻¹ * η) s = 1 := by simp
    rw [normOneParity_inv] at e
    exact congrArg Units.val e
  have hsplit : (∑ a ∈ (Finset.univ : Finset (ZMod p)ˣ).erase 1,
      chiC p (a : ZMod p) * (fourCycleTwistedTrace (projectiveDilation a) / ((p : ℂ)-1))) =
        splitTorusSum μ + chiC p (-1) + 1 := by
    refine Eq.trans ?_ (split_class_sum hp2 hμ)
    apply sum_congr rfl; intro a ha
    rw [fourCycleTwistedTrace_dilation a (ne_of_mem_erase ha)]
    change _ = chiC p (a : ZMod p) * _
    field_simp
  have hns : (∑ s ∈ (Finset.univ : Finset U).erase 1,
      (η s : ℂ) * (fourCycleTwistedTrace (normOneProjectivePerm h₂ α ha s) / (p+1))) =
        -(normOneTraceSum (K := K) (chiC p) 1 - chiC p (-1) - 1) := by
    refine Eq.trans ?_ (congrArg Neg.neg (normOne_truncated_trace hp2 h₂ (normOneParity_ne_one hp2 h₂).symm))
    rw [← sum_neg_distrib]
    apply sum_congr rfl; intro s hs
    rw [fourCycleTwistedTrace_nonsplit hp2 h₂ α ha (ne_of_mem_erase hs)]
    simp only [MonoidHom.one_apply, Units.val_one, one_mul]
    rw [neg_mul, neg_mul, neg_div, mul_neg, neg_inj]
    change (η s : ℂ) * ((↑p + 1) * (η s : ℂ) * _ / _) = _
    rw [mul_assoc ((p : ℂ) + 1), mul_div_cancel_left₀ _ hp'', ← mul_assoc, hη, one_mul]
  rw [hsplit, hns]
  dsimp [μ]
  ring

/-- The magnitude of the scalar in the twisted Steinberg trace formula is at most `2p`. -/
theorem norm_twisted_steinberg_scalar_le (hp2 : p ≠ 2) (h₂ : Module.finrank (ZMod p) K = 2) :
    ‖(1/2 : ℂ) * (splitTorusSum (MulChar.equivToUnitHom (chiC p)) +
      normOneTraceSum (K := K) (chiC p) 1)‖ ≤ 2 * (p : ℝ) := by
  have hχ : chiC p ≠ 1 := by
    apply (MulChar.ringHomComp_ne_one_iff (RingHom.injective_int (Int.castRingHom ℂ))).mpr
    apply quadraticChar_ne_one
    rwa [ZMod.ringChar_zmod_n]
  have hs := norm_splitTorusSum_le hp2 (MulChar.equivToUnitHom (chiC p))
  have hn := normOneTraceSum_norm_le h₂ (chiC p) hχ 1
  rw [ZMod.card] at hn
  rw [norm_mul]
  norm_num
  linarith [norm_add_le (splitTorusSum (MulChar.equivToUnitHom (chiC p))) (normOneTraceSum (K := K) (chiC p) 1)]

end Sarkozy.DLK
