module

public import Supplement.PhysicalSelectedJointMeanExpansion

/-! Group the three positive matching letters on a fixed multisite assignment.
The nonempty-Q coefficient is the difference between the full and the empty-Q
products on the same comparison diagonals. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.MeanSupport

open Finset Function Sarkozy.RecordExpansion Sarkozy.TheoremC Sarkozy.BracketEnergy ChosenMiddle

inductive Coarse | inactive | generic | matching | fold deriving DecidableEq

instance : Fintype Coarse where
  elems := {.inactive,.generic,.matching,.fold}
  complete t := by cases t <;> decide

def coarse : MeanLetter → Coarse
  | .eadd | .hdiag | .matching => .matching
  | .fold => .fold
  | .gpol => .generic
  | .other => .inactive

def visible {J : Type} (f : J → Bool) (τ : J → MeanLetter) (a : J) := if f a then coarse (τ a) else .inactive

def noQ {J : Type} (f : J → Bool) (τ : J → MeanLetter) : Prop := ∀ a,f a=true → τ a≠.matching

section Tensor
variable {J T : Type} [Fintype J] [DecidableEq J] [Fintype T] {X : J → Type}
  [∀ a,Fintype (X a)] [∀ a,DecidableEq (X a)]

/-- Sum exactly the dependent tensor words satisfying a separate eligibility
condition in each coordinate. This identity permits signed outside tests. -/
theorem restricted_tensor (p : ∀ a,T → SlotMeasure (X a)) (allowed : J → T → Prop) [∀ a,DecidablePred (allowed a)] :
    (∑ τ∈univ.filter (fun τ : J → T => ∀ a,allowed a (τ a)),tensorLaw fun a => p a (τ a))=
      tensorLaw fun a => ∑ t∈univ.filter (allowed a),p a t := by
  classical
  let q (a : J) (t : T) := if allowed a t then p a t else 0
  have sites (a) : (∑ t∈univ.filter (allowed a),p a t)=∑ t,q a t := by rw [sum_filter]
  rw [funext sites,tensorLaw_sum,sum_filter]
  apply sum_congr rfl
  intro τ _
  by_cases h : ∀ a,allowed a (τ a)
  · rw [ite_eq_left h]
    exact congrArg tensorLaw (funext fun a => (ite_eq_left (h a)).symm)
  · rw [ite_eq_right h]
    obtain ⟨a,ha⟩ := not_forall.mp h
    exact (tensorLaw_eq_zero_of_factor _ a (ite_eq_right ha)).symm

/-- Form the scalar word value after the full restricted tensor has been
assembled. -/
theorem restricted_energy (p : ∀ a,T → SlotMeasure (X a)) (allowed : J → T → Prop) [∀ a,DecidablePred (allowed a)]
    (F : (∀ a,X a) → ℝ) :
    (∑ τ∈univ.filter (fun τ : J → T => ∀ a,allowed a (τ a)),diagonalIntegral (tensorLaw fun a => p a (τ a)) F)=
      diagonalIntegral (tensorLaw fun a => ∑ t∈univ.filter (allowed a),p a t) F := by
  rw [←restricted_tensor]
  simp only [diagonalIntegral,multilinearIntegral,LinearMap.sum_apply]

end Tensor

variable {J : Type} [Fintype J] [DecidableEq J] {X : J → Type}
  [∀ a,Fintype (X a)] [∀ a,DecidableEq (X a)]

noncomputable def room (f : J → Bool) (σ : J → Coarse) (emptyQ : Bool) (a : J) (t : MeanLetter) :=
  (if f a then coarse t else Coarse.inactive)=σ a ∧ (emptyQ=true → f a=true → t≠.matching)

noncomputable def fibreSum (μ : ∀ a,SlotMeasure (X a)) (p : ∀ a,MeanLetter → SlotMeasure (X a))
    (f : J → Bool) (σ : J → Coarse) (emptyQ : Bool) (F : (∀ a,X a) → ℝ) := open Classical in
  ∑ τ∈univ.filter (fun τ : J → MeanLetter => ∀ a,room f σ emptyQ a (τ a)),value μ p f τ F

theorem fibre_eq (μ : ∀ a,SlotMeasure (X a)) (p : ∀ a,MeanLetter → SlotMeasure (X a))
    (f : J → Bool) (σ : J → Coarse) (emptyQ : Bool) (F : (∀ a,X a) → ℝ) :
    open Classical in fibreSum μ p f σ emptyQ F=diagonalIntegral
      (tensorLaw fun a => ∑ t∈univ.filter (room f σ emptyQ a),letterAt μ p f a t) F := by
  classical
  unfold fibreSum value
  exact restricted_energy (fun a t => letterAt μ p f a t) (room f σ emptyQ) F

/-- Every member of the coarse support is either inactive or one of the three
middle letters used by the matching and odd/even-fold families. -/
def Fits (f : J → Bool) (σ : J → Coarse) := ∀ a,σ a=.inactive ↔ f a=false

omit [Fintype J] [DecidableEq J] [∀ a,DecidableEq (X a)] in
/-- The site contribution on a genuine coarse assignment. Filling a matching
site allows E-add and H with an optional Q tag. -/
theorem sum_room (μ : ∀ a,SlotMeasure (X a)) (p : ∀ a,MeanLetter → SlotMeasure (X a))
    (f : J → Bool) (σ : J → Coarse) (hfit : Fits f σ) (emptyQ : Bool) (a : J) :
    open Classical in (∑ t∈univ.filter (room f σ emptyQ a),letterAt μ p f a t)=
      match σ a with
      | .inactive => μ a
      | .generic => p a .gpol
      | .fold => p a .fold
      | .matching => p a .eadd+p a .hdiag+(if emptyQ then 0 else p a .matching) := by
  classical
  have he := hfit a
  cases h : σ a <;> cases hf : f a <;> simp only [h,hf] at he
  all_goals first | grind | skip
  all_goals rw [sum_filter,sum_meanLetter]
  all_goals cases emptyQ <;> simp [room,letterAt,coarse,h,hf]

end Sarkozy.RecordInduction.Selected.Repair.MeanSupport
