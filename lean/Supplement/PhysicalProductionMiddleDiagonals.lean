module

public import Supplement.PhysicalProductionDiagonals
public import Supplement.PhysicalProductionMiddleMass

/-! The reserved diagonals in the physical middle wrapping and matching packets. Each
nonconstant pattern queries two distinct injective labels with at least twelve repeats each. -/

@[expose] public section

namespace Sarkozy.RecordInduction.Production

open Finset Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.PartVRecords Sarkozy.Labellings Sarkozy.TheoremC
  Sarkozy.UpperComparison Sarkozy.Comparison Sarkozy.Structured Sarkozy.RecordExpansion
  Sarkozy.EnvelopeEnergiesPaper Sarkozy.MiddleComparison

/-- The emission defining the reserved diagonal reads layer zero of the source graph. -/
def middleDiagonalEmission {n : ℕ} [NeZero n] (t : PType) (φ : t.Pat) (v : Slot) :
    t.field.Obj × Fin n := (t.pat φ v.1,0)

private theorem repeated_middle : ∀ t : PType, t ≠ .L → t ≠ .C → ∀ φ : t.Pat,
    ∃ a b : t.field.Obj, a ≠ b ∧
      12 ≤ (univ.filter fun v : Slot => t.pat φ v.1 = a).card ∧
      12 ≤ (univ.filter fun v : Slot => t.pat φ v.1 = b).card := by
  decide +kernel

variable {X : Type} [Fintype X] [DecidableEq X]

noncomputable def middleDiagonal (F : MiddleFieldLaws X) : MidIdx → FiniteLaw (Slot → X)
  | (true,⟨t,φ⟩) => emit (F.two t.field) (middleDiagonalEmission t φ)
  | (false,⟨t,φ⟩) => emit (F.one t.field) (middleDiagonalEmission t φ)

private theorem folded_layer : ∀ v : Slot,
    (reservedCut.foldPlus v).1 = v.1 ∧ layerFin (reservedCut.foldPlus v).2.2 = 0 := by
  decide +kernel

/-- This law is the actual reserved-cut diagonal used in the middle norm bracket. -/
theorem middle_diagonal_eq (F : MiddleFieldLaws X) (i : MidIdx) :
    env F i = signedIntegral (middleDiagonal F i).weight := by
  have hm : plusMarginal reservedCut (midComponent F i).weight =
      halfMarginalPlus reservedCut (signedIntegral (midComponent F i).weight) := by
    funext x
    simp [plusMarginal,halfMarginalPlus,signedIntegral,mul_ite]
  unfold env
  rw [hm]
  rcases i with ⟨b,⟨t,φ⟩⟩
  cases b <;> rw [midComponent,diagonalLaw_halfMarginalPlus_emit]
  · apply congrArg (fun σ => signedIntegral (emit (F.one t.field) σ).weight)
    funext v
    simp only [midDiagEmission,middleDiagonalEmission,(folded_layer v).1]
  · apply congrArg (fun σ => signedIntegral (emit (F.two t.field) σ).weight)
    funext v
    simp only [midEmission,middleDiagonalEmission,(folded_layer v).1,(folded_layer v).2]

variable {ι : Type} [Fintype ι] [DecidableEq ι] (pr : ι → ℕ) [∀ j, Fact (pr j).Prime]

private theorem middle_graph_moment {n : ℕ} [NeZero n] (hp : ∀ j, 64 ≤ pr j)
    (t : PType) (φ : t.Pat) (hL : t ≠ .L) (hC : t ≠ .C)
    (G : OrientedGraph (t.field.Obj × Fin n)) (hne : ∀ j, (injLabellings (ZMod (pr j)) G).Nonempty) :
    MixedLpBound (emit (blockGraphLaw pr G hne) (middleDiagonalEmission t φ)) 66 1 := by
  apply mixedLpBound_emit_tensor (fun j => graphLaw G (hne j)) _ (by norm_num)
  obtain ⟨a,b,hab,ha,hb⟩ := repeated_middle t hL hC φ
  have hdist : (a,(0:Fin n)) ≠ (b,0) := fun h => hab (congrArg Prod.fst h)
  have hcount (c : t.field.Obj) : (univ.filter fun v : Slot =>
      middleDiagonalEmission (n := n) t φ v = (c,0)).card =
      (univ.filter fun v : Slot => t.pat φ v.1 = c).card := by
    simp only [middleDiagonalEmission,Prod.mk.injEq,and_true]
  intro j
  have h64 := hp j
  have h := graphLaw_two_labels (by omega : pr j ≠ 2) (by exact_mod_cast h64) G (hne j)
    (middleDiagonalEmission t φ) hdist (by decide : 0 < 12)
    ((hcount a).symm ▸ ha) ((hcount b).symm ▸ hb)
  norm_num at h
  exact h

variable (hne : MiddleNonempty pr)
    (root : FiniteLaw (ZMod 6 × Fin 2 → BlockLabel pr))

/-- Every nonconstant middle change has a certified unit mixed 66-moment on the full
72 slots. The diagonal samples the one- or two-layer graph law used in the original record. -/
theorem middle_diagonal_L66 (hp : ∀ j, 64 ≤ pr j) (i : MidIdx) (hL : i.2.1 ≠ .L) (hC : i.2.1 ≠ .C) :
    MixedLpBound (middleDiagonal (middleBlockFieldLaws pr hne root) i) 66 1 := by
  rcases i with ⟨b,⟨t,φ⟩⟩
  cases t <;> cases b <;> first | contradiction |
    exact middle_graph_moment pr hp _ φ hL hC _ _

/-- Every changed or deleted middle diagonal has uniform marginals, including the constants. -/
theorem middle_diagonal_uniform (i : MidIdx) (hL : i.2.1 ≠ .L) :
    HasUniformMarginals (middleDiagonal (middleBlockFieldLaws pr hne root) i) := by
  intro v f
  rcases i with ⟨b,⟨t,φ⟩⟩
  cases t <;> cases b <;> first | contradiction |
    (rw [middleDiagonal,expect_emit]; exact blockGraphLaw_vertex_uniform pr _ _ _ _)

end Sarkozy.RecordInduction.Production
