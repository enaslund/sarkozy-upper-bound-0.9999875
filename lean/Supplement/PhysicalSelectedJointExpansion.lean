module

public import Sarkozy.EnvelopesPaper.Mean

/-! Finite positive-tag expansion of a reserved-cut form, with the all-reference
choice removed once. The statement applies to any choice of matching increment. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair

open Finset Sarkozy.TheoremC Sarkozy.RecordExpansion

private theorem tag_sum {T V : Type} [Fintype T] [AddCommMonoid V] (u q : V) (r : T → V) :
    (∑ o : Option (Option T),o.elim u (fun x => x.elim q r)) = u+(q+∑ i,r i) := by
  rw [Fintype.sum_option,Fintype.sum_option]
  rfl

variable {J : Type} [Fintype J] [DecidableEq J] {X : J → Type} [∀ j,Fintype (X j)] [∀ j,DecidableEq (X j)]
  {T : J → Type} [∀ j,Fintype (T j)]

/-- The empty tag uses the reference, the second tag the chosen increment, and all
remaining tags use an individual positive reserved record. -/
noncomputable def taggedAtom (u q : ∀ b, SlotMeasure (X b)) (r : ∀ b,T b → SlotMeasure (X b)) (b : J) :
    Option (Option (T b)) → SlotMeasure (X b) :=
  fun o => o.elim (u b) (fun x => x.elim (q b) (r b))

noncomputable def taggedEnergy (u q : ∀ b, SlotMeasure (X b)) (r : ∀ b,T b → SlotMeasure (X b))
    (Z : (reservedCut.Half → ∀ b,X b) → ℝ) (τ : ∀ b,Option (Option (T b))) : ℝ :=
  reservedCut.form (tensorLaw fun b => taggedAtom u q r b (τ b)) Z Z

/-- All positive-tag terms except the all-reference term, on its original finite set of sites. -/
noncomputable def taggedCredit (u q : ∀ b, SlotMeasure (X b)) (r : ∀ b,T b → SlotMeasure (X b))
    (Z : (reservedCut.Half → ∀ b,X b) → ℝ) : ℝ :=
  open Classical in ∑ τ ∈ univ.erase (fun b => (none : Option (Option (T b)))),taggedEnergy u q r Z τ

theorem taggedCredit_nonneg (u q : ∀ b,SlotMeasure (X b)) (r : ∀ b,T b → SlotMeasure (X b))
    (hu : ∀ b,reservedCut.Positive (u b)) (hq : ∀ b,reservedCut.Positive (q b))
    (hr : ∀ b i,reservedCut.Positive (r b i)) (Z : (reservedCut.Half → ∀ b,X b) → ℝ) :
    0 ≤ taggedCredit u q r Z := by
  classical
  unfold taggedCredit
  apply sum_nonneg
  intro τ _
  refine (ReflectionCut.Positive.tensor (fun b => ?_)).nonneg Z
  rcases τ b with _|(_|i)
  · exact hu b
  · exact hq b
  · exact hr b i

theorem tagged_expansion (u n q : ∀ b,SlotMeasure (X b)) (r : ∀ b,T b → SlotMeasure (X b))
    (h : ∀ b,n b-u b = ∑ t,r b t) (Z : (reservedCut.Half → ∀ b,X b) → ℝ) :
    reservedCut.form (tensorLaw fun b => n b+q b) Z Z =
      reservedCut.form (tensorLaw u) Z Z + taggedCredit u q r Z := by
  classical
  have hs (b : J) : n b+q b = ∑ i,taggedAtom u q r b i := by
    rw [show (∑ i,taggedAtom u q r b i) = u b + (q b + ∑ i,r b i) from tag_sum ..,←h]
    abel
  rw [funext hs,tensorLaw_sum]
  unfold ReflectionCut.form
  rw [LinearMap.sum_apply]
  let empty := fun b => (none : Option (Option (T b)))
  exact (add_sum_erase _ (taggedEnergy u q r Z) (mem_univ empty)).symm

end Sarkozy.RecordInduction.Selected.Repair
