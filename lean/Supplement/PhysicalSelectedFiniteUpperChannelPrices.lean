module

public import Supplement.PhysicalSelectedFiniteUpperChannelWords
public import Supplement.PhysicalSelectedTaggedReserved

/-! Exact scalar marginalization over the raw/excess record at a changed
site. Requiring at least one excess is subtraction of the all-raw word. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
open Finset Sarkozy.RecordExpansion RecordMixture
open Classical
set_option maxRecDepth 4096
variable {J : Type} [Fintype J] [DecidableEq J]

/-- The background price is charged only to an unchanged site. -/
def scalarEntry (p : J → ChangeType → ℝ) (b : J → ℝ) (a : J) (e : Option ChangeType) :=
  e.elim (b a) (p a)

private def taggedScalar (p : J → ChangeType × Bool → ℝ) (b : J → ℝ) (a : J) (o : Option (ChangeType × Bool)) :=
  o.elim (b a) (p a)

private def maskedScalar (p : J → ChangeType × Bool → ℝ) (b : J → ℝ) (a : J) (s : Option ChangeType) (v : Bool) :=
  s.elim (if v then 0 else b a) (fun e=>p a (e,v))

omit [DecidableEq J] in
private theorem reserved_scalar (p : J → ChangeType × Bool → ℝ) (b : J → ℝ) (o : J → Option (ChangeType × Bool)) :
    reservedWeight p b o=∏a,taggedScalar p b a (o a) := by
  unfold reservedWeight partialWeight inactiveWeight
  rw [←prod_mul_distrib]
  apply prod_congr rfl
  intro a _
  cases h : o a <;> simp [taggedScalar]

omit [Fintype J] [DecidableEq J] in
private theorem supported_entry (p : J → ChangeType × Bool → ℝ) (b : J → ℝ) (κ : J → Option ChangeType)
    (m : J → Bool) (h : onChanged κ m) (a : J) :
    taggedScalar p b a (joinChannel κ m a)=maskedScalar p b a (κ a) (m a) := by
  cases he : κ a with
  | some e => simp [taggedScalar,maskedScalar,joinChannel,he]
  | none =>
    have empty : m a=false := by
      cases hv : m a with
      | false => rfl
      | true => have bad := h a hv;simp only [he,Option.isSome_none,Bool.false_eq_true] at bad
    simp [taggedScalar,maskedScalar,joinChannel,he,empty]

omit [DecidableEq J] in
private theorem unsupported_scalar (p : J → ChangeType × Bool → ℝ) (b : J → ℝ) (κ : J → Option ChangeType)
    (m : J → Bool) (h : ¬onChanged κ m) : ∏a,maskedScalar p b a (κ a) (m a)=0 := by
  rw [onChanged] at h
  obtain ⟨a,off⟩ := not_forall.mp h
  obtain ⟨v,off⟩ := not_imp.mp off
  apply prod_eq_zero (mem_univ a)
  cases he : κ a with
  | some e => exact (off (by rw [he];rfl)).elim
  | none => simp [maskedScalar,v]

private theorem sum_masks (p : J → ChangeType × Bool → ℝ) (b : J → ℝ) (W : Finset (J → Option ChangeType))
    (M : Finset (J → Bool)) :
    (∑o∈univ.filter (fun o=>signedProjection o∈W ∧ excessMask o∈M),reservedWeight p b o)=
      ∑κ∈W,∑m∈M,∏a,maskedScalar p b a (κ a) (m a) := by
  rw [←sum_channel_words W M]
  apply sum_congr rfl
  intro κ _
  calc
    _ = ∑m∈M.filter (onChanged κ),∏a,maskedScalar p b a (κ a) (m a) :=
      sum_congr rfl (fun m hm=>(reserved_scalar _ _ _).trans (prod_congr rfl (fun a _=>supported_entry p b κ m (mem_filter.mp hm).2 a)))
    _ = _ := sum_subset (filter_subset ..) (fun m hm h=>unsupported_scalar _ _ _ _ (fun on=>h (mem_filter.mpr ⟨hm,on⟩)))

/-- Finite identity for the family of words with at least one positive
remainder. The full and raw terms use exactly the same background. -/
theorem excess_scalar (p : J → ChangeType × Bool → ℝ) (b : J → ℝ) (W : Finset (J → Option ChangeType)) :
    (∑o∈univ.filter (fun o=>signedProjection o∈W ∧ excessMask o∈univ.erase (fun _=>false)),reservedWeight p b o)=
      (∑κ∈W,∏a,scalarEntry (fun a e=>p a (e,true)+p a (e,false)) b a (κ a))-
      (∑κ∈W,∏a,scalarEntry (fun a e=>p a (e,false)) b a (κ a)) := by
  rw [sum_masks,←sum_sub_distrib]
  apply sum_congr rfl
  intro κ _
  let w (a : J) := maskedScalar p b a (κ a)
  have tot : (∑m : J → Bool,∏a,w a (m a))=∏a,scalarEntry (fun a e=>p a (e,true)+p a (e,false)) b a (κ a) := by
    rw [←Fintype.prod_sum]
    apply prod_congr rfl
    intro a _
    rw [Fintype.sum_bool]
    cases h : κ a <;> simp [w,maskedScalar,scalarEntry,h]
  have zero : (∏a,w a false)=∏a,scalarEntry (fun a e=>p a (e,false)) b a (κ a) := by
    apply prod_congr rfl
    intro a _
    cases h : κ a <;> simp [w,maskedScalar,scalarEntry,h]
  have eq := add_sum_erase univ (fun m : J → Bool=>∏a,w a (m a)) (mem_univ (fun _=>false))
  rw [tot,zero] at eq
  exact eq_sub_of_add_eq' eq

omit [DecidableEq J] in
theorem reserved_one (p : J → ChangeType × Bool → ℝ) (o : J → Option (ChangeType × Bool)) :
    reservedWeight p (fun _=>1) o=partialWeight p o := by
  simp only [reservedWeight,inactiveWeight,ite_self,prod_const_one,mul_one]

end Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
