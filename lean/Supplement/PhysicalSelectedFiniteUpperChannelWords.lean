module

public import Supplement.PhysicalSelectedFiniteUpperAllChangeMoments

/-! Bijection between actual split-channel words and a signed orientation
together with a supported raw/excess mask. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.FiniteUpper

open Finset Sarkozy.TheoremC Sarkozy.RecordExpansion
open Classical
set_option maxRecDepth 4096

variable {J : Type} [Fintype J] [DecidableEq J]

def signedProjection (o : J → Option (ChangeType × Bool)) (a : J) := (o a).map Prod.fst

def excessMask (o : J → Option (ChangeType × Bool)) (a : J) : Bool :=
  match o a with | none=>false | some (_,m)=>m

def joinChannel (κ : J → Option ChangeType) (m : J → Bool) (a : J) := (κ a).map (fun e=>(e,m a))

def onChanged (κ : J → Option ChangeType) (m : J → Bool) := ∀a,m a=true → (κ a).isSome=true

omit [Fintype J] [DecidableEq J] in
private theorem supported_mask (o : J → Option (ChangeType × Bool)) : onChanged (signedProjection o) (excessMask o) := by
  intro a
  cases h : o a <;> simp [excessMask,signedProjection,h]

omit [Fintype J] [DecidableEq J] in
private theorem split_join (κ : J → Option ChangeType) (m : J → Bool) (hm : onChanged κ m) :
    signedProjection (joinChannel κ m)=κ ∧ excessMask (joinChannel κ m)=m := by
  constructor
  · funext a
    cases h : κ a <;> simp [signedProjection,joinChannel,h]
  · funext a
    cases h : κ a with
    | some e => simp [excessMask,joinChannel,h]
    | none =>
      have off : m a=false := by
        cases k : m a with
        | false => rfl
        | true => have z := hm a k;simp only [h,Option.isSome_none,Bool.false_eq_true] at z
      simp [excessMask,joinChannel,h,off]

omit [Fintype J] [DecidableEq J] in
private theorem join_split (o : J → Option (ChangeType × Bool)) : joinChannel (signedProjection o) (excessMask o)=o := by
  funext a
  cases h : o a with
  | none => simp [joinChannel,excessMask,signedProjection,h]
  | some z => rcases z with ⟨e,m⟩;simp [joinChannel,excessMask,signedProjection,h]

/-- The unused entries of a Boolean excess mask give no multiplicity.
Any mask family and any set of signed orientations can be used. -/
theorem sum_channel_words (W : Finset (J → Option ChangeType)) (M : Finset (J → Bool))
    (z : (J → Option (ChangeType × Bool)) → ℝ) :
    (∑κ∈W,∑m∈M.filter (onChanged κ),z (joinChannel κ m))=
      ∑o∈univ.filter (fun o => signedProjection o∈W ∧ excessMask o∈M),z o := by
  classical
  let pairs := (W ×ˢ M).filter (fun x => onChanged x.1 x.2)
  have pack : (∑x∈pairs,z (joinChannel x.1 x.2))=∑κ∈W,∑m∈M.filter (onChanged κ),z (joinChannel κ m) := by
    simp only [pairs,sum_filter,sum_product]
  rw [←pack]
  apply sum_bij (fun x _=>joinChannel x.1 x.2)
  · intro x hx
    obtain ⟨m,on⟩ := mem_filter.mp hx
    obtain ⟨hw,hm⟩ := mem_product.mp m
    exact mem_filter.mpr ⟨mem_univ _,(split_join x.1 x.2 on).1.symm ▸ hw,(split_join x.1 x.2 on).2.symm ▸ hm⟩
  · intro x hx y hy eq
    have xok := (mem_filter.mp hx).2
    have yok := (mem_filter.mp hy).2
    apply Prod.ext
    · exact (split_join x.1 x.2 xok).1.symm.trans ((congrArg signedProjection eq).trans (split_join y.1 y.2 yok).1)
    · exact (split_join x.1 x.2 xok).2.symm.trans ((congrArg excessMask eq).trans (split_join y.1 y.2 yok).2)
  · intro o ho
    have pair := (mem_filter.mp ho).2
    exact ⟨(signedProjection o,excessMask o),mem_filter.mpr ⟨mem_product.mpr pair,supported_mask o⟩,join_split o⟩
  · exact fun _ _=>rfl

end Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
