module

public import Supplement.FourCycleLine
public import Supplement.FourCycleTorus
public import Sarkozy.Characters.GaussJacobi
public import Mathlib.FieldTheory.Finite.Trace

/-!
# The nonsplit torus in the four-cycle estimate

The norm-one subgroup of a quadratic extension of a finite field of size
`q` is the group of `(q+1)`st roots of unity. The parameterization by a
projective line converts its character transform into the line sum of §15.
-/

@[expose] public section

open Finset

namespace Sarkozy.DLK

section
variable (F K : Type*) [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K]

/-- The norm-one torus in the quadratic extension, realized inside its units. -/
abbrev NormOneTorus := rootsOfUnity (Fintype.card F + 1) K

variable {F K}

noncomputable local instance torusFintype : Fintype (NormOneTorus F K) := Fintype.ofFinite _

/-- A quadratic extension has a point moved by Frobenius. -/
theorem quadratic_frobenius_moves (h₂ : Module.finrank F K = 2) :
    ∃ α : K, FiniteField.frobeniusAlgHom F K α ≠ α := by
  by_contra! h
  have he : FiniteField.frobeniusAlgHom F K = 1 := by ext a; exact h a
  have ho := FiniteField.orderOf_frobeniusAlgHom F K
  rw [he, orderOf_one, h₂] at ho
  omega

omit [Fintype K] in
private theorem outside_of_moved {α : K} (ha : FiniteField.frobeniusAlgHom F K α ≠ α) :
    α ∉ Set.range (algebraMap F K) := by
  rintro ⟨a,rfl⟩
  exact ha ((FiniteField.frobeniusAlgHom F K).commutes a)

omit [Fintype K] in
theorem normOne_affine_ne_zero {α : K} (ha : FiniteField.frobeniusAlgHom F K α ≠ α) (a : F) :
    algebraMap F K a + α ≠ 0 := by
  intro h
  apply outside_of_moved ha
  exact ⟨-a, by rw [map_neg]; linear_combination -h⟩

/-- The map from extension-field units into the torus, given by conjugation divided by
the original unit. Its exponent is `q-1`. -/
def frobeniusRatio (h₂ : Module.finrank F K = 2) : Kˣ →* NormOneTorus F K :=
  (powMonoidHom (Fintype.card F - 1)).codRestrict _ fun z => by
    classical
    rw [mem_rootsOfUnity]
    change (z ^ (Fintype.card F - 1)) ^ (Fintype.card F + 1) = 1
    rw [← pow_mul]
    have he : (Fintype.card F - 1) * (Fintype.card F + 1) = Fintype.card K - 1 := by
      rw [Module.card_eq_pow_finrank (K := F) (V := K), h₂, Nat.sub_mul]
      have hq : 1 ≤ Fintype.card F := Fintype.card_pos
      simp only [Nat.mul_add, Nat.mul_one, Nat.one_mul, sq]
      omega
    rw [he, ← Fintype.card_units]
    exact pow_card_eq_one

private theorem frobeniusRatio_val (h₂ : Module.finrank F K = 2) (z : Kˣ) :
    ((frobeniusRatio h₂ z).val : K) = FiniteField.frobeniusAlgHom F K z / (z : K) := by
  change ↑(z ^ (Fintype.card F - 1)) = (z : K) ^ Fintype.card F / (z : K)
  rw [Units.val_pow_eq_pow_val, eq_div_iff z.ne_zero, ← pow_succ,
    Nat.sub_add_cancel (show 1 ≤ Fintype.card F from Fintype.card_pos)]

/-- One torus element for every finite affine-line argument, with the point at infinity
mapped to the identity. -/
noncomputable def normOneParam (h₂ : Module.finrank F K = 2) (α : K)
    (ha : FiniteField.frobeniusAlgHom F K α ≠ α) : Option F → NormOneTorus F K
  | none => 1
  | some m => frobeniusRatio h₂ (Units.mk0 _ (normOne_affine_ne_zero ha m))

/-- Affine coordinate formula for the projective-line parametrization. -/
theorem normOneParam_some_val (h₂ : Module.finrank F K = 2) {α : K}
    (ha : FiniteField.frobeniusAlgHom F K α ≠ α) (m : F) :
    ((normOneParam h₂ α ha (some m)).val : K) =
      (algebraMap F K m + FiniteField.frobeniusAlgHom F K α) / (algebraMap F K m + α) := by
  rw [normOneParam, frobeniusRatio_val, Units.val_mk0, map_add, AlgHom.commutes]

/-- The torus parameterization is a bijection for every point moved by Frobenius. -/
theorem normOneParam_bijective (h₂ : Module.finrank F K = 2) {α : K}
    (ha : FiniteField.frobeniusAlgHom F K α ≠ α) :
    Function.Bijective (normOneParam h₂ α ha) := by
  classical
  have hnot (m : F) : normOneParam h₂ α ha (some m) ≠ 1 := by
    intro he
    have he' := congrArg (fun v : NormOneTorus F K => (v.val : K)) he
    rw [normOneParam_some_val] at he'
    change _ = 1 at he'
    exact ha (add_left_cancel ((div_eq_one_iff_eq (normOne_affine_ne_zero ha m)).mp he'))
  have hinj : Function.Injective (normOneParam h₂ α ha) := by
    rintro (_|a) (_|b) he
    · rfl
    · exact (hnot b he.symm).elim
    · exact (hnot a he).elim
    · have he' := congrArg (fun v : NormOneTorus F K => (v.val : K)) he
      rw [normOneParam_some_val, normOneParam_some_val] at he'
      have h := (div_eq_div_iff (normOne_affine_ne_zero ha a) (normOne_affine_ne_zero ha b)).mp he'
      have hz : (algebraMap F K a - algebraMap F K b) *
          (α - FiniteField.frobeniusAlgHom F K α) = 0 := by linear_combination h
      have e := (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr ha.symm)
      exact congrArg some ((algebraMap F K).injective (sub_eq_zero.mp e))
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, le_antisymm
    (Fintype.card_le_of_injective _ hinj) ?_⟩
  rw [Fintype.card_option, ← Nat.card_eq_fintype_card]
  exact card_rootsOfUnity _ _


/-- The norm-one torus has one more point than the base field. -/
theorem normOneTorus_card (h₂ : Module.finrank F K = 2) :
    Nat.card (NormOneTorus F K) = Fintype.card F + 1 := by
  obtain ⟨α, ha⟩ := quadratic_frobenius_moves h₂
  rw [← Nat.card_congr (Equiv.ofBijective _ (normOneParam_bijective h₂ ha)),
    Nat.card_eq_fintype_card, Fintype.card_option]

/-- Every torus element is a Frobenius quotient of a unit of the extension. -/
theorem frobeniusRatio_surjective (h₂ : Module.finrank F K = 2) :
    Function.Surjective (frobeniusRatio h₂) := by
  obtain ⟨α, ha⟩ := quadratic_frobenius_moves h₂
  intro v
  obtain ⟨m, rfl⟩ := (normOneParam_bijective h₂ ha).2 v
  cases m with
  | none => exact ⟨1, map_one _⟩
  | some m => exact ⟨_, rfl⟩

/-- A base-field unit has Frobenius quotient one. -/
theorem frobeniusRatio_base (h₂ : Module.finrank F K = 2) (c : Fˣ) :
    frobeniusRatio h₂ (Units.map (algebraMap F K).toMonoidHom c) = 1 := by
  apply Subtype.ext
  apply Units.ext
  rw [frobeniusRatio_val]
  change FiniteField.frobeniusAlgHom F K (algebraMap F K (c : F)) / algebraMap F K (c : F) = 1
  rw [AlgHom.commutes, div_self ((map_ne_zero _).mpr c.ne_zero)]

/-- The kernel of the Frobenius quotient is exactly the embedded base-field units. -/
theorem frobeniusRatio_eq_one_iff (h₂ : Module.finrank F K = 2) (z : Kˣ) :
    frobeniusRatio h₂ z = 1 ↔ ∃ c : Fˣ, Units.map (algebraMap F K).toMonoidHom c = z := by
  classical
  let i := Units.map (algebraMap F K).toMonoidHom
  let k : Fˣ → (frobeniusRatio h₂).ker := fun c => ⟨i c, frobeniusRatio_base h₂ c⟩
  have hi : Function.Injective k :=
    fun _ _ h => Units.map_injective (algebraMap F K).injective (congrArg Subtype.val h)
  have hsize := Subgroup.card_ker_mul_card_of_surjective (frobeniusRatio_surjective h₂)
  rw [normOneTorus_card h₂, Nat.card_units, Nat.card_eq_fintype_card (α := K),
    Module.card_eq_pow_finrank (K := F) (V := K), h₂] at hsize
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  have hmul : (Fintype.card F - 1) * (Fintype.card F + 1) = Fintype.card F ^ 2 - 1 := by
    rw [Nat.sub_mul]; simp only [Nat.mul_add, Nat.mul_one, Nat.one_mul, sq]; omega
  have hc : Nat.card Fˣ = Nat.card (frobeniusRatio h₂).ker := by
    rw [Nat.card_units, Nat.card_eq_fintype_card]
    exact Nat.eq_of_mul_eq_mul_right (by positivity) (hmul.trans hsize.symm)
  let : Fintype (frobeniusRatio h₂).ker := Fintype.ofFinite _
  have hk := (Fintype.bijective_iff_injective_and_card k).mpr ⟨hi, by simpa only
    [← Nat.card_eq_fintype_card] using hc⟩
  constructor
  · intro hz
    obtain ⟨c, e⟩ := hk.surjective ⟨z,hz⟩
    exact ⟨c, congrArg Subtype.val e⟩
  · rintro ⟨c,rfl⟩
    exact frobeniusRatio_base h₂ c

/-- Character transform `C(κ)` of the nonsplit torus. -/
noncomputable def normOneTransform (χ : MulChar K ℂ) (κ : NormOneTorus F K →* ℂˣ) : ℂ :=
  ∑ v : NormOneTorus F K, (κ v : ℂ) * χ ((v.val : K) - 1)

omit [Fintype K] in
private theorem character_div (χ : MulChar K ℂ) (x y : K) (hy : y ≠ 0) :
    χ (x/y) = χ x / χ y := by
  symm
  apply (div_eq_iff ((isUnit_iff_ne_zero.mpr hy).map χ).ne_zero).mpr
  rw [← map_mul, div_mul_cancel₀ x hy]

/-- The exact nonsplit torus transform modulus follows from the line sum. The
restriction of the chosen character to the base units need only be nontrivial. -/
theorem normOneTransform_norm (h₂ : Module.finrank F K = 2) (χ : MulChar K ℂ)
    (hχ : ∃ u : Fˣ, χ (algebraMap F K (u : F)) ≠ 1)
    (κ : NormOneTorus F K →* ℂˣ) :
    ‖normOneTransform χ κ‖ = Real.sqrt (Fintype.card F) := by
  classical
  obtain ⟨α,ha⟩ := quadratic_frobenius_moves h₂
  let L (m : F) := algebraMap F K m + α
  let δ := FiniteField.frobeniusAlgHom F K α - α
  have hδ : δ ≠ 0 := sub_ne_zero.mpr ha
  let Ξ : MulChar K ℂ := MulChar.ofUnitHom (κ.comp (frobeniusRatio h₂)) * χ⁻¹
  have hΞ (u : Kˣ) : Ξ (u : K) = (κ (frobeniusRatio h₂ u) : ℂ) / χ (u : K) := by
    simp only [Ξ, MulChar.mul_apply, MulChar.ofUnitHom_coe, MonoidHom.comp_apply,
      MulChar.inv_apply_eq_inv', div_eq_mul_inv]
  obtain ⟨u,hu⟩ := hχ
  have hbase : ∃ a : Fˣ, Ξ (algebraMap F K (a : F)) ≠ 1 := by
    refine ⟨u, ?_⟩
    let v : Kˣ := Units.map (algebraMap F K).toMonoidHom u
    have he : frobeniusRatio h₂ v = 1 := by
      apply Subtype.ext
      apply Units.ext
      change ((frobeniusRatio h₂ v).val : K) = 1
      rw [frobeniusRatio_val]
      change FiniteField.frobeniusAlgHom F K (algebraMap F K (u : F)) / _ = _
      rw [AlgHom.commutes]
      exact div_self v.ne_zero
    change Ξ (v : K) ≠ 1
    rw [hΞ, he, map_one, Units.val_one, one_div, inv_ne_one]
    exact hu
  have hterm (m : F) : (κ (normOneParam h₂ α ha (some m)) : ℂ) *
      χ (((normOneParam h₂ α ha (some m)).val : K) - 1) = χ δ * Ξ (L m) := by
    let z : Kˣ := Units.mk0 _ (normOne_affine_ne_zero ha m)
    have e : (((normOneParam h₂ α ha (some m)).val : K) - 1) = δ / L m := by
      rw [normOneParam_some_val]
      dsimp [L, δ]
      field_simp [normOne_affine_ne_zero ha m]
      ring
    rw [e, character_div _ _ _ (normOne_affine_ne_zero ha m)]
    change _ = χ δ * Ξ (z : K)
    rw [hΞ]
    change (κ (frobeniusRatio h₂ z) : ℂ) * (χ δ / χ (z : K)) = _
    ring
  have heq : normOneTransform χ κ = χ δ * ∑ m, Ξ (L m) := by
    unfold normOneTransform
    rw [← (normOneParam_bijective h₂ ha).sum_comp (fun v => (κ v : ℂ) * χ ((v.val : K) - 1)),
      Fintype.sum_option]
    simp_rw [hterm]
    simp only [normOneParam, map_one, Units.val_one, OneMemClass.coe_one, sub_self,
      MulChar.map_zero, zero_add, mul_zero, ← mul_sum]
  have hn : ‖χ δ‖ = 1 := Complex.norm_eq_one_of_mem_rootsOfUnity
    (χ.apply_mem_rootsOfUnity (Units.mk0 _ hδ))
  rw [heq, norm_mul, hn, one_mul]
  exact quadraticExtension_line_sum Ξ h₂ hbase (outside_of_moved ha)

omit [Fintype F] in
/-- Every complex multiplicative character on the base field extends to the finite
extension. The equality includes the extension by zero at the origin. -/
theorem exists_extension_character (χ : MulChar F ℂ) :
    ∃ χ' : MulChar K ℂ, ∀ a : F, χ' (algebraMap F K a) = χ a := by
  classical
  let i := Units.map (algebraMap F K).toMonoidHom
  have hi : Function.Injective i := Units.map_injective (algebraMap F K).injective
  let e : Fˣ ≃* i.range := MulEquiv.ofBijective i.rangeRestrict
    ⟨fun _ _ h => hi (congrArg Subtype.val h), i.rangeRestrict_surjective⟩
  obtain ⟨ξ,hξ⟩ := MonoidHom.domRestrict_surjective ℂ i.range
    ((MulChar.equivToUnitHom χ).comp e.symm.toMonoidHom)
  refine ⟨MulChar.ofUnitHom ξ, fun a => ?_⟩
  by_cases ha : a = 0
  · rw [ha, map_zero, MulChar.map_zero, MulChar.map_zero]
  · let u := Units.mk0 a ha
    have he := DFunLike.congr_fun hξ (e u)
    change ξ (i u) = MulChar.equivToUnitHom χ (e.symm (e u)) at he
    rw [e.symm_apply_apply] at he
    change MulChar.ofUnitHom ξ ((i u : Kˣ) : K) = χ (u : F)
    rw [MulChar.ofUnitHom_coe, he, MulChar.coe_equivToUnitHom]

/-- Trace of a torus element, computed in the extension field. -/
theorem normOne_algebraMap_trace (h₂ : Module.finrank F K = 2) (s : NormOneTorus F K) :
    algebraMap F K (Algebra.trace F K (s.val : K)) = (s.val : K) + (s.val : K)⁻¹ := by
  rw [FiniteField.algebraMap_trace_eq_sum_pow, h₂, Finset.sum_range_succ,
    Finset.sum_range_one, pow_zero, pow_one, pow_one, Nat.card_eq_fintype_card]
  congr 1
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_succ]
  simpa only [Units.val_pow_eq_pow_val, Units.val_one] using
    congrArg Units.val ((mem_rootsOfUnity _ _).mp s.property)

/-- The nonsplit trace sum of §15, with the character evaluated in the base field. -/
noncomputable def normOneTraceSum (χ : MulChar F ℂ) (ψ : NormOneTorus F K →* ℂˣ) : ℂ :=
  ∑ s : NormOneTorus F K, ∑ t : NormOneTorus F K,
    (ψ s : ℂ) * χ (Algebra.trace F K (s.val : K) - Algebra.trace F K (t.val : K))

/-- Twisting the torus character by the inverse of the restricted extension character. -/
noncomputable def normOneTwist (χ' : MulChar K ℂ) (ψ : NormOneTorus F K →* ℂˣ) :
    NormOneTorus F K →* ℂˣ :=
  ψ / (MulChar.equivToUnitHom χ').comp (NormOneTorus F K).subtype

private theorem normOneTraceSum_term (h₂ : Module.finrank F K = 2)
    (χ : MulChar F ℂ) (χ' : MulChar K ℂ) (hχ : ∀ a : F, χ' (algebraMap F K a) = χ a)
    (ψ : NormOneTorus F K →* ℂˣ) (s w : NormOneTorus F K) :
    (ψ s : ℂ) * χ (Algebra.trace F K (s.val : K) - Algebra.trace F K ((s*w).val : K)) =
      χ' ((w.val : K)⁻¹ - 1) * ((normOneTwist χ' ψ s : ℂ) * χ' (((s^2*w).val : K) - 1)) := by
  rw [← hχ, map_sub, normOne_algebraMap_trace h₂, normOne_algebraMap_trace h₂]
  let a := (s.val : K)
  let b := (w.val : K)
  have ha : a ≠ 0 := s.val.ne_zero
  have hb : b ≠ 0 := w.val.ne_zero
  have h : a + a⁻¹ - (a*b + (a*b)⁻¹) = (b⁻¹ - 1) * (a^2*b - 1) / a := by
    field_simp
    ring
  simp only [normOneTwist, MonoidHom.div_apply, Units.val_div_eq_div_val, MonoidHom.comp_apply,
    MulChar.coe_equivToUnitHom, Subgroup.coe_mul, Subgroup.coe_pow, Units.val_mul,
    Units.val_pow_eq_pow_val]
  change (ψ s : ℂ) * χ' (a + a⁻¹ - (a*b + (a*b)⁻¹)) =
    χ' (b⁻¹ - 1) * (((ψ s : ℂ) / χ' a) * χ' (a^2*b - 1))
  rw [h, character_div _ _ _ ha, map_mul]
  ring

private theorem square_transform_sum {G : Type*} [CommGroup G] [Fintype G]
    [Fintype (G →* ℂˣ)] [DecidableEq (G →* ℂˣ)] (ρ : G →* ℂˣ) (f : G → ℂ) :
    (∑ w : G, f w⁻¹ * ∑ s : G, (ρ s : ℂ) * f (s^2*w)) =
      ∑ κ ∈ Finset.univ.filter (fun κ : G →* ℂˣ => κ^2 = ρ),
        (∑ v : G, (κ v : ℂ) * f v)^2 := by
  classical
  let A (κ : G →* ℂˣ) := ∑ v, (κ v : ℂ) * f v
  have shift (κ : G →* ℂˣ) (w : G) :
      (∑ s, (κ s : ℂ) * f (s*w)) = (κ w⁻¹ : ℂ) * A κ := by
    unfold A
    rw [← (Equiv.mulRight w).bijective.sum_comp (fun v => (κ v : ℂ) * f v), mul_sum]
    apply sum_congr rfl; intro s _
    change _ = (κ w⁻¹ : ℂ) * ((κ (s*w) : ℂ) * f (s*w))
    simp only [map_inv, map_mul, Units.val_mul, Units.val_inv_eq_inv_val]
    field_simp
  have filter (w : G) := torus_square_filter ρ (fun v => f (v*w))
  simp_rw [filter, shift, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl; intro κ _
  calc
    _ = (∑ w : G, (κ w⁻¹ : ℂ) * f w⁻¹) * A κ := by
      rw [sum_mul]
      apply sum_congr rfl; intro w _; ring
    _ = _ := by
      rw [inv_involutive.bijective.sum_comp (fun v : G => (κ v : ℂ) * f v), sq]

noncomputable local instance torusDualFintype : Fintype (NormOneTorus F K →* ℂˣ) :=
  Fintype.ofFinite _

open scoped Classical in
/-- Exact expansion of the nonsplit trace sum over the square roots of its twist. -/
theorem normOneTraceSum_eq_sum_sq (h₂ : Module.finrank F K = 2)
    (χ : MulChar F ℂ) (χ' : MulChar K ℂ) (hχ : ∀ a : F, χ' (algebraMap F K a) = χ a)
    (ψ : NormOneTorus F K →* ℂˣ) :
    normOneTraceSum χ ψ =
      ∑ κ ∈ Finset.univ.filter (fun κ : NormOneTorus F K →* ℂˣ => κ^2 = normOneTwist χ' ψ),
        normOneTransform χ' κ ^ 2 := by
  classical
  let f (v : NormOneTorus F K) := χ' ((v.val : K) - 1)
  unfold normOneTransform
  rw [← square_transform_sum (normOneTwist χ' ψ) f]
  unfold normOneTraceSum
  simp_rw [mul_sum]
  rw [sum_comm (s := (univ : Finset (NormOneTorus F K))) (f := fun w s =>
    f w⁻¹ * ((normOneTwist χ' ψ s : ℂ) * f (s^2*w)))]
  apply sum_congr rfl; intro s _
  rw [← (Equiv.mulLeft s).bijective.sum_comp (fun t : NormOneTorus F K =>
    (ψ s : ℂ) * χ (Algebra.trace F K (s.val : K) - Algebra.trace F K (t.val : K)))]
  apply sum_congr rfl; intro w _
  simpa only [f, Equiv.coe_mulLeft, Subgroup.coe_inv, Units.val_inv_eq_inv_val] using
    normOneTraceSum_term h₂ χ χ' hχ ψ s w

/-- The nonsplit torus estimate for every nontrivial base-field character and every
torus character, with the extension of the base character constructed in the proof. -/
theorem normOneTraceSum_norm_le (h₂ : Module.finrank F K = 2) (χ : MulChar F ℂ)
    (hχ : χ ≠ 1) (ψ : NormOneTorus F K →* ℂˣ) :
    ‖normOneTraceSum χ ψ‖ ≤ 2 * Fintype.card F := by
  classical
  obtain ⟨χ',hres⟩ := exists_extension_character (K := K) χ
  obtain ⟨u,hu⟩ := MulChar.ne_one_iff.mp hχ
  have hu' : χ' (algebraMap F K (u : F)) ≠ 1 := by rwa [hres]
  let S := Finset.univ.filter (fun κ : NormOneTorus F K →* ℂˣ => κ^2 = normOneTwist χ' ψ)
  rw [normOneTraceSum_eq_sum_sq h₂ χ χ' hres]
  calc
    _ ≤ ∑ κ ∈ S, ‖normOneTransform χ' κ ^ 2‖ := norm_sum_le _ _
    _ = S.card * (Fintype.card F : ℝ) := by
      simp [norm_pow, normOneTransform_norm h₂ χ' ⟨u, hu'⟩, Real.sq_sqrt]
    _ ≤ _ := by
      gcongr
      exact_mod_cast torus_square_roots_card_le_two (normOneTwist χ' ψ)

/-- The element called `-1` on the nonsplit torus. Its membership follows from
the parity of the base field cardinality. -/
def normOneNegOne (F K : Type*) [Field F] [Fintype F] [Field K] (hF : ringChar F ≠ 2) :
    NormOneTorus F K :=
  ⟨-1, by
    rw [mem_rootsOfUnity]
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    change (-1 : K) ^ (Fintype.card F + 1) = 1
    apply Even.neg_one_pow
    exact (Nat.odd_iff.mpr (FiniteField.odd_card_of_char_ne_two hF)).add_odd odd_one⟩

omit [Fintype K] [Algebra F K] in
private theorem normOneNegOne_sq (hF : ringChar F ≠ 2) :
    normOneNegOne F K hF ^ 2 = 1 := by
  apply Subtype.ext
  apply Units.ext
  simp only [Subgroup.coe_pow, Units.val_pow_eq_pow_val, OneMemClass.coe_one, Units.val_one]
  change (-1 : K)^2 = 1
  ring

omit [Fintype K] in
open scoped Classical in
/-- The square-root filter in the nonsplit expansion has cardinality
`1 + ρ(-1)` (so exactly two when the twist is even). -/
theorem normOneTwist_roots_card (hF : ringChar F ≠ 2) (χ' : MulChar K ℂ)
    (ψ : NormOneTorus F K →* ℂˣ) :
    ((Finset.univ.filter (fun κ : NormOneTorus F K →* ℂˣ => κ^2 = normOneTwist χ' ψ)).card : ℂ) =
      1 + (normOneTwist χ' ψ (normOneNegOne F K hF) : ℂ) := by
  classical
  apply torus_square_roots_card _ _ (normOneNegOne_sq hF)
  intro h
  have he := congrArg (fun x : NormOneTorus F K => (x.val : K)) h
  change (-1 : K) = 1 at he
  apply Ring.neg_one_ne_one_of_char_ne_two hF
  apply (algebraMap F K).injective
  rwa [map_neg, map_one]

/-- An odd twist annihilates the nonsplit trace sum. -/
theorem normOneTraceSum_eq_zero_of_odd (h₂ : Module.finrank F K = 2) (hF : ringChar F ≠ 2)
    (χ : MulChar F ℂ) (χ' : MulChar K ℂ) (hχ : ∀ a : F, χ' (algebraMap F K a) = χ a)
    (ψ : NormOneTorus F K →* ℂˣ)
    (hodd : (normOneTwist χ' ψ (normOneNegOne F K hF) : ℂ) = -1) :
    normOneTraceSum χ ψ = 0 := by
  classical
  rw [normOneTraceSum_eq_sum_sq h₂ χ χ' hχ]
  have hc := normOneTwist_roots_card hF χ' ψ
  rw [hodd, add_neg_cancel] at hc
  have hc' : (Finset.univ.filter (fun κ : NormOneTorus F K →* ℂˣ => κ^2 = normOneTwist χ' ψ)).card = 0 :=
    Nat.cast_eq_zero.mp hc
  rw [Finset.card_eq_zero.mp hc', Finset.sum_empty]

/-- Membership in the root-of-unity model is exactly norm one. -/
theorem mem_normOneTorus_iff (h₂ : Module.finrank F K = 2) (x : Kˣ) :
    x ∈ NormOneTorus F K ↔ Algebra.norm F (x : K) = 1 := by
  rw [mem_rootsOfUnity, ← (algebraMap F K).injective.eq_iff, map_one,
    FiniteField.algebraMap_norm_eq_pow_sum, h₂, Finset.sum_range_succ, Finset.sum_range_one,
    pow_zero, pow_one, add_comm, Nat.card_eq_fintype_card]
  constructor
  · intro h
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using congrArg Units.val h
  · intro h
    apply Units.ext
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using h

end

section
variable {p : ℕ} [Fact p.Prime]
noncomputable local instance quadraticFieldFintype : Fintype (GaloisField p 2) :=
  Fintype.ofFinite _

/-- The paper's actual quadratic-character nonsplit sum for each odd prime. -/
theorem nonsplitTorusSum_norm_le (hp2 : p ≠ 2)
    (ψ : NormOneTorus (ZMod p) (GaloisField p 2) →* ℂˣ) :
    ‖normOneTraceSum (Characters.chiC p) ψ‖ ≤ 2 * (p : ℝ) := by
  have hχ : Characters.chiC p ≠ 1 := by
    apply (MulChar.ringHomComp_ne_one_iff (RingHom.injective_int (Int.castRingHom ℂ))).mpr
    apply quadraticChar_ne_one
    rwa [ZMod.ringChar_zmod_n]
  simpa only [ZMod.card] using
    normOneTraceSum_norm_le (GaloisField.finrank p (by decide : 2 ≠ 0)) (Characters.chiC p) hχ ψ

end
end Sarkozy.DLK
