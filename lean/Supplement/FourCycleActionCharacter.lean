module

public import Supplement.FourCycleActionClasses

/-! # Character of the ordered-pair representation on the projective classes -/

@[expose] public section

namespace Sarkozy.DLK
open Finset Matrix Sarkozy.Target

variable {p : ℕ} [Fact p.Prime]
local notation "P" => Option (ZMod p)

noncomputable def pairCharacter (e : Equiv.Perm P) : ℂ :=
  Matrix.trace (Matrix.permMatrixHom (R := ℂ) (projectivePairPerm e))

def fixedLines (e : Equiv.Perm P) : Finset P := univ.filter (fun x => e x = x)

/-- With `n` fixed projective points, the pair action fixes exactly `n²-n`
ordered pairs of distinct points. -/
theorem pairCharacter_eq (e : Equiv.Perm P) :
    pairCharacter e = (((fixedLines e).card * (fixedLines e).card - (fixedLines e).card : ℕ) : ℂ) := by
  let S := univ.filter (fun x : distinctPairs p => projectivePairPerm e x = x)
  have he : Function.fixedPoints (projectivePairPerm e) = (S : Set (distinctPairs p)) := by
    ext x; simp [S, Function.fixedPoints, Function.IsFixedPt]
  change Matrix.trace (Equiv.Perm.permMatrix ℂ (projectivePairPerm e).symm) = _
  rw [Matrix.trace_permutation, Function.fixedPoints_symm, he, Set.ncard_coe_finset, ← offDiag_card]
  congr 1
  apply card_bij (fun (x : distinctPairs p) _ => x.val)
  · intro x hx
    have h := (mem_filter.mp hx).2
    apply mem_offDiag.mpr
    exact ⟨mem_filter.mpr ⟨mem_univ _, congrArg (fun y : distinctPairs p => y.val.1) h⟩,
      mem_filter.mpr ⟨mem_univ _, congrArg (fun y : distinctPairs p => y.val.2) h⟩,
      (mem_filter.mp x.property).2⟩
  · intro a _ b _ h; exact Subtype.ext h
  · intro y hy
    obtain ⟨ha,hb,hne⟩ := mem_offDiag.mp hy
    let x : distinctPairs p := ⟨y, mem_filter.mpr ⟨mem_univ _, hne⟩⟩
    refine ⟨x, mem_filter.mpr ⟨mem_univ _, Subtype.ext (Prod.ext ?_ ?_)⟩, rfl⟩
    exacts [(mem_filter.mp ha).2, (mem_filter.mp hb).2]

theorem pairCharacter_one :
    pairCharacter (1 : Equiv.Perm P) = ((p+1 : ℕ) : ℂ) * (p : ℂ) := by
  rw [pairCharacter_eq]
  have h : fixedLines (1 : Equiv.Perm P) = univ := by simp [fixedLines]
  rw [h, card_univ, Fintype.card_option, ZMod.card, Nat.mul_succ, Nat.add_sub_cancel]
  push_cast
  rfl

theorem fixedLines_translation : fixedLines (projectiveTranslation (p := p)) = {none} := by
  ext x
  cases x <;> simp [fixedLines, projectiveTranslation]

theorem pairCharacter_translation : pairCharacter (projectiveTranslation (p := p)) = 0 := by
  rw [pairCharacter_eq]
  simp [fixedLines_translation]

theorem fixedLines_dilation {a : (ZMod p)ˣ} (ha : a ≠ 1) :
    fixedLines (projectiveDilation a) = {none, some 0} := by
  ext x
  cases x with
  | none => simp [fixedLines, projectiveDilation]
  | some x =>
    simp [fixedLines, projectiveDilation]
    constructor
    · intro hx
      by_contra h
      exact ha (Units.ext (mul_right_cancel₀ h (hx.trans (one_mul x).symm)))
    · rintro rfl; exact mul_zero _

theorem pairCharacter_dilation {a : (ZMod p)ˣ} (ha : a ≠ 1) :
    pairCharacter (projectiveDilation a) = 2 := by
  rw [pairCharacter_eq]
  simp [fixedLines_dilation ha]

variable {K : Type*} [Field K] [Fintype K] [Algebra (ZMod p) K]
local notation "U" => NormOneTorus (ZMod p) K

theorem fixedLines_nonsplit (h₂ : Module.finrank (ZMod p) K = 2)
    (α : K) (ha : FiniteField.frobeniusAlgHom (ZMod p) K α ≠ α) {s : U} (hs : s ≠ 1) :
    fixedLines (normOneProjectivePerm h₂ α ha s) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  let e := normOneLineEquiv h₂ α ha
  have hh : e.symm (s * e x) = x := (mem_filter.mp hx).2
  have himg := congrArg e hh
  rw [e.apply_symm_apply] at himg
  exact hs (mul_right_cancel (himg.trans (one_mul _).symm))

theorem pairCharacter_nonsplit (h₂ : Module.finrank (ZMod p) K = 2)
    (α : K) (ha : FiniteField.frobeniusAlgHom (ZMod p) K α ≠ α) {s : U} (hs : s ≠ 1) :
    pairCharacter (normOneProjectivePerm h₂ α ha s) = 0 := by
  rw [pairCharacter_eq]
  simp [fixedLines_nonsplit h₂ α ha hs]

end Sarkozy.DLK
