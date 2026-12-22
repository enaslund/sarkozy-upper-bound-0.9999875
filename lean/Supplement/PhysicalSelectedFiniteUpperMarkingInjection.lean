module

public import Supplement.PhysicalSelectedFiniteUpperEmbeddedParity
public import Supplement.PhysicalSelectedFiniteUpperSignedPackets

/-! The empty and singleton matching markings used by the unframed mean term
are disjoint subfamilies of the full even-skew comparison. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.FiniteUpper

open Finset Sarkozy.TheoremC Sarkozy.RecordExpansion
open Classical

variable {J : Type} [Fintype J] [DecidableEq J]

noncomputable def upperOnly (U : Finset J) := univ.filter (fun u : J → Option ChangeType =>
  (markedSites u).Nonempty ∧ markedSites u⊆U)

noncomputable def matchingMark (σ : J → MeanSupport.Coarse) : Option ↥(matchingMask σ) → Finset J
  | none => ∅
  | some a => {a.val}

omit [DecidableEq J] in
private theorem matchingMark_sub (σ : J → MeanSupport.Coarse) (m : Option ↥(matchingMask σ)) :
    matchingMark σ m⊆matchingMask σ := by
  cases m with
  | none => exact empty_subset _
  | some a => exact singleton_subset_iff.mpr a.property

omit [DecidableEq J] in
private theorem matchingMark_inj (σ : J → MeanSupport.Coarse) : Function.Injective (matchingMark σ) := by
  intro x y h
  cases x <;> cases y <;> simp_all [matchingMark]

noncomputable def allowedMark (u : J → Option ChangeType) (σ : J → MeanSupport.Coarse)
    (m : Option ↥(matchingMask σ)) := if Even ((skewSites u).card+(foldMask σ).card) then m=none else m.isSome=true

noncomputable def upperMarkings (U : Finset J) (σ : J → MeanSupport.Coarse) :=
  ((upperOnly U) ×ˢ (univ : Finset (Option ↥(matchingMask σ)))).filter (fun x => allowedMark x.1 σ x.2)

private theorem inserted_even (U M : Finset J) (dis : Disjoint U M) (σ : J → MeanSupport.Coarse)
    (hm : supportedInside σ M) {x : (J → Option ChangeType) × Option ↥(matchingMask σ)}
    (hx : x∈upperMarkings U σ) : insertMiddle x.1 σ (matchingMark σ x.2)∈touchingEven U := by
  have hu := (mem_filter.mp (mem_product.mp (mem_filter.mp hx).1).1).2
  have ht := matchingMark_sub σ x.2
  apply mem_filter.mpr
  refine ⟨mem_univ _,inserted_touches U M dis x.1 hu.2 hu.1 σ hm _ ht,?_⟩
  rw [inserted_skew_card U M dis x.1 hu.2 σ hm _ ht]
  have h := (mem_filter.mp hx).2
  by_cases parity : Even ((skewSites x.1).card+(foldMask σ).card)
  · rw [allowedMark,ite_eq_left parity] at h
    simpa only [h,matchingMark,card_empty,add_zero] using parity
  · rw [allowedMark,ite_eq_right parity] at h
    cases he : x.2 with
    | none => simp [he] at h
    | some j =>
      rw [matchingMark,card_singleton]
      obtain ⟨n,hn⟩ := Nat.not_even_iff_odd.mp parity
      exact ⟨n+1,by omega⟩

private theorem inserted_inj (U M : Finset J) (dis : Disjoint U M) (σ : J → MeanSupport.Coarse)
    (hm : supportedInside σ M) : Set.InjOn (fun x : (J → Option ChangeType) × Option ↥(matchingMask σ) =>
      insertMiddle x.1 σ (matchingMark σ x.2)) (upperMarkings U σ) := by
  intro x hx y hy eq
  have xu := (mem_filter.mp (mem_product.mp (mem_filter.mp hx).1).1).2.2
  have yu := (mem_filter.mp (mem_product.mp (mem_filter.mp hy).1).1).2.2
  have xt := matchingMark_sub σ x.2
  have yt := matchingMark_sub σ y.2
  apply Prod.ext
  · rw [←recover_upper U M dis x.1 xu σ hm _ xt,←recover_upper U M dis y.1 yu σ hm _ yt]
    exact congrArg (fun k => fun a => if a∈U then k a else none) eq
  · apply matchingMark_inj σ
    exact (recover_matching U M dis x.1 xu σ hm _ xt).symm.trans
      ((congrArg (fun k => matchingMask σ ∩ skewSites k) eq).trans (recover_matching U M dis y.1 yu σ hm _ yt))

/-- Each printed matching marking pays for one actual full orientation,
with the same middle pattern. -/
theorem marked_sum_le (U M : Finset J) (dis : Disjoint U M) (σ : J → MeanSupport.Coarse)
    (hm : supportedInside σ M) (z : (J → Option ChangeType) → ℝ) (hz : ∀κ,0≤z κ) :
    (∑x∈upperMarkings U σ,z (insertMiddle x.1 σ (matchingMark σ x.2))) ≤ ∑κ∈touchingEven U,z κ := by
  let ins := fun x : (J → Option ChangeType) × Option ↥(matchingMask σ) => insertMiddle x.1 σ (matchingMark σ x.2)
  have inj : Set.InjOn ins (upperMarkings U σ) := inserted_inj U M dis σ hm
  change (∑x∈upperMarkings U σ,z (ins x))≤_
  rw [←sum_image inj]
  apply sum_le_sum_of_subset_of_nonneg
  · intro κ hκ
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hκ
    exact inserted_even U M dis σ hm hx
  · exact fun κ _ _ => hz κ

end Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
