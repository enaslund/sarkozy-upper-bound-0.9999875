module

public import Supplement.PrincipalSeriesRows

/-! The line permutation representation modulo constants in affine
coordinates, with an optional scalar character. A class of functions has a
unique representative vanishing at infinity. -/

@[expose] public section

namespace Sarkozy.DLK.Steinberg
open Finset Sarkozy.Target
open scoped Classical

variable {p : ℕ} [Fact p.Prime]
local notation "P" => Option (ZMod p)
local notation "Γ" => ProjectiveGroup p
attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

def extend (f : ZMod p → ℂ) : P → ℂ := Option.elim' 0 f

noncomputable def pull (χ : Γ →* ℂ) (g : Γ) (f : ZMod p → ℂ) (x : ZMod p) : ℂ :=
  χ g⁻¹ * (extend f (g⁻¹.val (some x)) - extend f (g⁻¹.val none))

theorem extend_pull (χ : Γ →* ℂ) (g : Γ) (f : ZMod p → ℂ) (x : P) :
    extend (pull χ g f) x = χ g⁻¹ * (extend f (g⁻¹.val x) - extend f (g⁻¹.val none)) := by
  cases x <;> simp [extend, pull]

omit [Fact p.Prime] in
private theorem extend_add (f h : ZMod p → ℂ) (x : P) :
    extend (f+h) x = extend f x + extend h x := by cases x <;> simp [extend]

omit [Fact p.Prime] in
private theorem extend_smul (a : ℂ) (f : ZMod p → ℂ) (x : P) :
    extend (a • f) x = a * extend f x := by cases x <;> simp [extend]

noncomputable def onAffine (χ : Γ →* ℂ) : Representation ℂ Γ (ZMod p → ℂ) where
  toFun g := {
    toFun := pull χ g
    map_add' := by intro f h; funext x; simp only [pull, extend_add, Pi.add_apply]; ring
    map_smul' := by intro a f; funext x; simp only [pull, extend_smul, RingHom.id_apply,
      Pi.smul_apply, smul_eq_mul]; ring }
  map_one' := by
    apply LinearMap.ext
    intro f
    funext x
    change pull χ 1 f x = f x
    simp [pull, extend]
  map_mul' g h := by
    apply LinearMap.ext
    intro f
    funext x
    change pull χ (g*h) f x = pull χ g (pull χ h f) x
    simp only [pull, extend_pull, mul_inv_rev, map_mul, Subgroup.coe_mul, Equiv.Perm.mul_apply]
    ring

omit [Fact p.Prime] in
private theorem extend_single (x : ZMod p) (y : P) :
    extend (Pi.single (M := fun _ : ZMod p => ℂ) x 1) y = if y = some x then 1 else 0 := by
  cases y <;> simp [extend, Pi.single_apply]

private theorem affineCount (e : Equiv.Perm P) :
    (∑ x : ZMod p, ((if e (some x) = some x then 1 else 0 : ℂ) -
       (if e none = some x then 1 else 0 : ℂ))) = ((fixedLines e).card : ℂ) - 1 := by
  classical
  have h : ((fixedLines e).card : ℂ) =
      (if e none = none then 1 else 0 : ℂ) + ∑ x : ZMod p, (if e (some x) = some x then 1 else 0 : ℂ) := by
    rw [show ((fixedLines e).card : ℂ) = ∑ x ∈ fixedLines e, (1 : ℂ) by simp,
      fixedLines, sum_filter, Fintype.sum_option]
  rw [sum_sub_distrib, h]
  cases he : e none with
  | none => simp
  | some y => simp

theorem onAffine_character (χ : Γ →* ℂ) (g : Γ) :
    (onAffine χ).character g⁻¹ = χ g * (((fixedLines g.val).card : ℂ) - 1) := by
  classical
  rw [Representation.character, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (ZMod p))]
  change (∑ x : ZMod p, LinearMap.toMatrix' (onAffine χ g⁻¹) x x) = _
  simp only [LinearMap.toMatrix'_apply]
  change (∑ x : ZMod p, pull χ g⁻¹ (Pi.single (M := fun _ : ZMod p => ℂ) x 1) x) = _
  simp only [pull, inv_inv, extend_single, ← mul_sum, affineCount]

noncomputable def affineCoordinates (p : ℕ) [Fact p.Prime] :
    (ZMod p → ℂ) ≃ₗ[ℂ] (Fin p → ℂ) :=
  let e : Fin p ≃ ZMod p := Fintype.equivOfCardEq (by simp)
  { toFun := fun f i => f (e i)
    invFun := fun f x => f (e.symm x)
    left_inv := fun f => funext fun _ => congrArg f (e.apply_symm_apply _)
    right_inv := fun f => funext fun _ => congrArg f (e.symm_apply_apply _)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

noncomputable def representation (χ : Γ →* ℂ) : Representation ℂ Γ (Fin p → ℂ) :=
  ((affineCoordinates p).conjAlgEquiv ℂ).toMonoidHom.comp (onAffine χ)

theorem character_formula (χ : Γ →* ℂ) (g : Γ) :
    (representation χ).character g⁻¹ = χ g * (((fixedLines g.val).card : ℂ) - 1) := by
  change LinearMap.trace ℂ _ ((affineCoordinates p).conj (onAffine χ g⁻¹)) = _
  rw [LinearMap.trace_conj']
  exact onAffine_character χ g

end Sarkozy.DLK.Steinberg
