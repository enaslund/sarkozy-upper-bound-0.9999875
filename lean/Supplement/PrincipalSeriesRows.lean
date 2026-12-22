module

public import Supplement.PrincipalSeriesAction
public import Supplement.FourCycleProjectionTable

/-! Realization of the principal series of §15 on functions on the projective
line. The trace is a sum over fixed lines with their projective multipliers. -/

@[expose] public section

namespace Sarkozy.DLK.Principal
open Finset Sarkozy.Target
open scoped Classical

variable {p : ℕ} [Fact p.Prime]
local notation "P" => Option (ZMod p)
local notation "Γ" => ProjectiveGroup p
noncomputable local instance : Fintype (GaloisField p 2) := Fintype.ofFinite _
attribute [local instance] torusFintype
attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

noncomputable def onLines (μ : (ZMod p)ˣ →* ℂˣ) : Representation ℂ Γ (P → ℂ) where
  toFun g := {
    toFun := fun f x => (μ (multiplier g⁻¹ x) : ℂ) * f ((g⁻¹).val x)
    map_add' := fun f h => funext fun _ => mul_add _ _ _
    map_smul' := fun a f => funext fun _ => mul_left_comm _ _ _ }
  map_one' := by
    apply LinearMap.ext
    intro f
    funext x
    change (μ (multiplier (1 : Γ)⁻¹ x) : ℂ) * f _ = _
    simp [multiplier_one]
  map_mul' g h := by
    apply LinearMap.ext
    intro f
    funext x
    change (μ (multiplier (g*h)⁻¹ x) : ℂ) * f _ =
      (μ (multiplier g⁻¹ x) : ℂ) * ((μ (multiplier h⁻¹ ((g⁻¹).val x)) : ℂ) * f _)
    rw [mul_inv_rev, multiplier_mul, map_mul, Units.val_mul]
    ac_rfl

theorem character_onLines (μ : (ZMod p)ˣ →* ℂˣ) (g : Γ) :
    (onLines μ).character g⁻¹ = ∑ x ∈ fixedLines g.val, (μ (multiplier g x) : ℂ) := by
  classical
  rw [Representation.character, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ P)]
  change (∑ x : P, LinearMap.toMatrix' (onLines μ g⁻¹) x x) = _
  rw [fixedLines, sum_filter]
  apply sum_congr rfl
  intro x _
  rw [LinearMap.toMatrix'_apply]
  change (μ (multiplier (g⁻¹)⁻¹ x) : ℂ) * (Pi.single (M := fun _ : P => ℂ) x 1) (((g⁻¹)⁻¹).val x) = _
  rw [inv_inv]
  by_cases h : g.val x = x <;> simp [h]

noncomputable def coordinates (p : ℕ) [Fact p.Prime] :
    (Option (ZMod p) → ℂ) ≃ₗ[ℂ] (Fin (p+1) → ℂ) :=
  let e : Fin (p+1) ≃ Option (ZMod p) := Fintype.equivOfCardEq (by simp)
  { toFun := fun f i => f (e i)
    invFun := fun f x => f (e.symm x)
    left_inv := fun f => funext fun _ => congrArg f (e.apply_symm_apply _)
    right_inv := fun f => funext fun _ => congrArg f (e.symm_apply_apply _)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

noncomputable def representation (μ : (ZMod p)ˣ →* ℂˣ) : Representation ℂ Γ (Fin (p+1) → ℂ) :=
  ((coordinates p).conjAlgEquiv ℂ).toMonoidHom.comp (onLines μ)

theorem character_formula (μ : (ZMod p)ˣ →* ℂˣ) (g : Γ) :
    (representation μ).character g⁻¹ = ∑ x ∈ fixedLines g.val, (μ (multiplier g x) : ℂ) := by
  change LinearMap.trace ℂ _ ((coordinates p).conj (onLines μ g⁻¹)) = _
  rw [LinearMap.trace_conj']
  exact character_onLines μ g

def translationLift (p : ℕ) [Fact p.Prime] : PlaneAut p :=
  columnFrame (1,0) (1,1) (by simp [wedge])

theorem translation_image : projectiveLinearAction p (translationLift p) = (unipotentClass p).val := by
  ext x
  cases x <;> simp [translationLift, unipotentClass, projectiveLinearAction, columnFrame,
    linearPoint, linePoint, projRep, projectiveTranslation, smul_eq_mul]

def dilationLift (a : (ZMod p)ˣ) : PlaneAut p :=
  columnFrame (a,0) (0,1) (by simp [wedge])

theorem dilation_image (a : (ZMod p)ˣ) :
    projectiveLinearAction p (dilationLift a) = (splitDilation p a).val := by
  ext x
  cases x <;> simp [dilationLift, splitDilation, projectiveLinearAction, columnFrame,
    linearPoint, linePoint, projRep, projectiveDilation, smul_eq_mul, mul_comm]

theorem translation_weight : multiplier (unipotentClass p) none = 1 := by
  rw [multiplier_lift translation_image, factor]
  have hc : lineScale (translationLift p) none = 1 := by
    apply scale_eq
    rw [translation_image]
    simp [translationLift, unipotentClass, projRep, columnFrame, projectiveTranslation]
  have hD : detUnit (translationLift p) = 1 := by
    apply Units.ext
    simp [detUnit, wedgeDet, wedge, translationLift, columnFrame]
  rw [hc, hD, one_pow, div_one]

private theorem det_dilation (a : (ZMod p)ˣ) : detUnit (dilationLift a) = a := by
  apply Units.ext
  simp [detUnit, wedgeDet, wedge, dilationLift, columnFrame]

theorem dilation_weight_zero (a : (ZMod p)ˣ) : multiplier (splitDilation p a) (some 0) = a := by
  rw [multiplier_lift (dilation_image a), factor]
  have hc : lineScale (dilationLift a) (some 0) = 1 := by
    apply scale_eq
    rw [dilation_image]
    simp [dilationLift, splitDilation, projRep, columnFrame, projectiveDilation]
  rw [hc, det_dilation, one_pow, div_one]

theorem dilation_weight_infty (a : (ZMod p)ˣ) : multiplier (splitDilation p a) none = a⁻¹ := by
  rw [multiplier_lift (dilation_image a), factor]
  have hc : lineScale (dilationLift a) none = a := by
    apply scale_eq
    rw [dilation_image]
    simp [dilationLift, splitDilation, projRep, columnFrame, projectiveDilation, smul_eq_mul]
  rw [hc, det_dilation, pow_two, div_eq_mul_inv, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]

/-- The three inverse-character columns needed by the normalized projector. -/
theorem rows (μ : (ZMod p)ˣ →* ℂˣ) (hμ : μ^2 ≠ 1) (hp2 : p ≠ 2)
    (α : GaloisField p 2) (ha : FiniteField.frobeniusAlgHom (ZMod p) _ α ≠ α) :
    SeriesRows (.principal μ hμ) hp2 α ha (representation μ) := by
  constructor
  · change (representation μ).character (unipotentClass p)⁻¹ = 1
    rw [character_formula μ (unipotentClass p), show (unipotentClass p).val = projectiveTranslation from rfl,
      fixedLines_translation, sum_singleton, translation_weight, map_one]
    rfl
  · intro a ha'
    change (representation μ).character (splitDilation p a)⁻¹ = _
    rw [character_formula μ (splitDilation p a), show (splitDilation p a).val = projectiveDilation a from rfl,
      fixedLines_dilation ha']
    simp [dilation_weight_zero, dilation_weight_infty, Series.splitValue, add_comm]
  · intro s hs
    change (representation μ).character (nonsplitClass α ha s)⁻¹ = 0
    rw [character_formula μ (nonsplitClass α ha s), show (nonsplitClass α ha s).val = normOneProjectivePerm (quadratic_rank p) α ha s from rfl,
      fixedLines_nonsplit _ _ _ hs, sum_empty]

end Sarkozy.DLK.Principal
