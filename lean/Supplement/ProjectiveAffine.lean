module

public import Supplement.SteinbergTable

/-! Projectivities fixing infinity in the affine chart of the projective line. -/

@[expose] public section

namespace Sarkozy.DLK
open Finset Sarkozy.Target

namespace Affine
attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent
variable {p : ℕ} [Fact p.Prime]
local notation "k" => ZMod p
local notation "Γ" => ProjectiveGroup p

/-- The translation by any field element, in the same chart as the unipotent row. -/
def shift (b : k) : Γ :=
  let A := columnFrame (p := p) (1,0) (b,1) (by simp [wedge])
  ⟨(Equiv.addRight b).optionCongr, A, Equiv.ext fun x => by
    cases x <;> simp [projectiveLinearAction, A, columnFrame, linearPoint, linePoint,
      projRep, smul_eq_mul]⟩

def affine (a : kˣ) (b : k) : Γ := shift b * splitDilation p a

@[simp] theorem affine_none (a : kˣ) (b : k) : (affine a b).val none = none := rfl
@[simp] theorem affine_some (a : kˣ) (b t : k) :
    (affine a b).val (some t) = some (a * t + b) := rfl

theorem affine_injective : Function.Injective (fun z : kˣ × k => affine z.1 z.2) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  have h₀ := congrArg (fun g : Γ => g.val (some 0)) h
  have h₁ := congrArg (fun g : Γ => g.val (some 1)) h
  simp only [affine_some, mul_zero, zero_add, Option.some.injEq, mul_one] at h₀ h₁
  subst d
  exact Prod.ext (Units.ext (add_right_cancel h₁)) rfl

theorem affine_of_fixes_infty (g : Γ) (hg : g.val none = none) : ∃ a b, affine a b = g := by
  cases he : g.val (some 0) with
  | none => exact False.elim (Option.some_ne_none _ (g.val.injective (he.trans hg.symm)))
  | some b =>
    let u := (shift b)⁻¹ * g
    have hs : u ∈ MulAction.stabilizer Γ (basePair p) := by
      apply Subtype.ext
      apply Prod.ext
      · change (shift b).val.symm (g.val (some 0)) = some 0
        rw [he]
        apply (shift b).val.injective
        rw [Equiv.apply_symm_apply]
        change some b = some (0+b)
        rw [zero_add]
      · change (shift b).val.symm (g.val none) = none
        rw [hg]; rfl
    rw [stabilizer_basePair_eq] at hs
    obtain ⟨a, ha⟩ := hs
    exact ⟨a,b,by rw [affine, ha]; simp [u]⟩

theorem affine_one_zero : affine (1 : kˣ) 0 = 1 := by
  apply Subtype.ext
  apply Equiv.ext
  intro x
  cases x <;> simp [Equiv.Perm.one_apply]

theorem affine_unipotent {b : k} (hb : b ≠ 0) :
    let d := splitDilation p (Units.mk0 b hb)
    affine 1 b = d * unipotentClass p * d⁻¹ := by
  dsimp only
  apply (eq_mul_inv_iff_mul_eq).mpr
  apply Subtype.ext
  apply Equiv.ext
  intro x
  cases x with
  | none => rfl
  | some x =>
    change some (1 * (b*x) + b) = some (b*(x+1))
    rw [one_mul, mul_add, mul_one]

theorem affine_split {a : kˣ} (ha : a ≠ 1) (b : k) :
    let h := shift (b / (1 - (a : k)))
    affine a b = h * splitDilation p a * h⁻¹ := by
  have hn : 1 - (a : k) ≠ 0 := sub_ne_zero.mpr fun he => ha (Units.ext he.symm)
  dsimp only
  apply (eq_mul_inv_iff_mul_eq).mpr
  apply Subtype.ext
  apply Equiv.ext
  intro x
  cases x with
  | none => rfl
  | some x =>
    change some (a * (x + b/(1-(a : k))) + b) = some (a*x + b/(1-(a : k)))
    congr 1
    field_simp
    ring

/-- Conjugation transports the fixed rational lines bijectively. -/
theorem fixed_count_conj (h g : Γ) :
    (fixedLines (h*g*h⁻¹).val).card = (fixedLines g.val).card := by
  classical
  have he : fixedLines (h*g*h⁻¹).val = (fixedLines g.val).map h.val.toEmbedding := by
    ext x
    simp only [fixedLines, mem_filter, mem_univ, true_and, mem_map, Equiv.toEmbedding_apply]
    change h.val (g.val (h.val.symm x)) = x ↔ _
    constructor
    · intro hx
      refine ⟨h.val.symm x, ?_, h.val.apply_symm_apply x⟩
      exact h.val.injective (hx.trans (h.val.apply_symm_apply x).symm)
    · rintro ⟨y, hy, rfl⟩
      rw [h.val.symm_apply_apply, hy]
  rw [he, card_map]

end Affine
end Sarkozy.DLK
