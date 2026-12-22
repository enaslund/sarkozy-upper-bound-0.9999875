module

public import Supplement.PhysicalSelectedJointMeanLetters

/-! Exact positive word expansion of each multisite mean support. The four
§24a families use disjoint patterns of labels. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair

open Finset Function Sarkozy.TheoremC Sarkozy.Variance Sarkozy.BracketEnergy Sarkozy.PaperFrame Sarkozy.Comparison Sarkozy.OpsVariance Sarkozy.RecordExpansion ChosenMiddle

namespace MeanSupport

/-- A multisite word either belongs to one of the four allocated families or
is carried in the residual. The letter outside the active support is ignored. -/
inductive Family | alpha | matching | odd | even | residual deriving DecidableEq

instance : Fintype Family where
  elems := {.alpha,.matching,.odd,.even,.residual}
  complete t := by cases t <;> decide

variable {J : Type} [Fintype J] [DecidableEq J]

def count (f : J → Bool) (τ : J → MeanLetter) (p : MeanLetter → Bool) :=
  (univ.filter fun a => f a && p (τ a)).card

def polarized (f : J → Bool) (τ : J → MeanLetter) : Prop :=
  ∀ a,f a=true → τ a=.eadd ∨ τ a=.gpol

/-- Families (i)–(iv) of §24a at the exact sites selected by the mask. -/
noncomputable def family (f : J → Bool) (τ : J → MeanLetter) : Family := open Classical in
  let k := count f τ (· == .fold)
  let q := count f τ (· == .matching)
  let n := count f τ fun t => t==.eadd || t==.hdiag || t==.matching
  if polarized f τ then .alpha else if count f τ (· == .other)≠0 then .residual
  else if k=0 ∧ q≠0 ∧ 2≤n then .matching
  else if (k=1 ∨ k=3 ∨ k=5) ∧ 1≤n then .odd
  else if k=2 ∨ k=4 ∨ k=6 then .even else .residual

variable {X : J → Type} [∀ a,Fintype (X a)] [∀ a,DecidableEq (X a)]

noncomputable def letterAt (μ : ∀ a,SlotMeasure (X a)) (p : ∀ a,MeanLetter → SlotMeasure (X a))
    (f : J → Bool) (a : J) (r : MeanLetter) : SlotMeasure (X a) :=
  if f a then p a r else if r=.other then μ a else 0

noncomputable def value (μ : ∀ a,SlotMeasure (X a)) (p : ∀ a,MeanLetter → SlotMeasure (X a))
    (f : J → Bool) (τ : J → MeanLetter) (F : (∀ a,X a) → ℝ) : ℝ :=
  diagonalIntegral (tensorLaw fun a => letterAt μ p f a (τ a)) F

noncomputable def amount (μ : ∀ a,SlotMeasure (X a)) (p : ∀ a,MeanLetter → SlotMeasure (X a))
    (f : J → Bool) (F : (∀ a,X a) → ℝ) (c : Family) :=
  ∑ τ∈univ.filter (fun t => family f t=c),value μ p f τ F

theorem total (μ K : ∀ a,SlotMeasure (X a)) (p : ∀ a,MeanLetter → SlotMeasure (X a))
    (h : ∀ a,∑ t,p a t=K a) (f : J → Bool) (F : (∀ a,X a) → ℝ) :
    (∑ τ,value μ p f τ F)=supportEnergy μ K F f := by
  have he (a) : (if f a then K a else μ a)=∑ r,letterAt μ p f a r := by
    cases hf : f a with
    | false => simp [letterAt,hf]
    | true => simpa only [letterAt,hf,ite_true] using (h a).symm
  unfold supportEnergy
  rw [funext he,tensorLaw_sum]
  simp only [value,diagonalIntegral,multilinearIntegral,LinearMap.sum_apply]

/-- Disjoint finite partition before any evaluation of the positive energies. -/
theorem amounts (μ K : ∀ a,SlotMeasure (X a)) (p : ∀ a,MeanLetter → SlotMeasure (X a))
    (h : ∀ a,∑ t,p a t=K a) (f : J → Bool) (F : (∀ a,X a) → ℝ) :
    (∑ c,amount μ p f F c)=supportEnergy μ K F f := by
  rw [←total μ K p h f F]
  exact sum_fiberwise_of_maps_to (s:=(univ : Finset (J → MeanLetter))) (t:=(univ : Finset Family))
    (g:=family f) (fun _ _ => mem_univ _) (fun τ => value μ p f τ F)

theorem value_mono (μ : ∀ a,SlotMeasure (X a)) (p q : ∀ a,MeanLetter → SlotMeasure (X a))
    (hμ : ∀ a,reservedCut.Positive (μ a)) (hp : ∀ a t,reservedCut.Positive (p a t))
    (hq : ∀ a t,reservedCut.Below (p a t) (q a t)) (f : J → Bool) (τ : J → MeanLetter) (F : (∀ a,X a) → ℝ) :
    value μ p f τ F≤value μ q f τ F := by
  have H : reservedCut.Below (tensorLaw fun a => letterAt μ p f a (τ a)) (tensorLaw fun a => letterAt μ q f a (τ a)) := by
    apply below_tensorLaw
    · intro a
      unfold letterAt
      split_ifs <;> first | exact hp a _ | exact hμ a | exact Variance.positive_zero _
    · intro a
      unfold letterAt
      split_ifs <;> first | exact hq a _ | exact below_refl _ _
  have hh := H.nonneg (barHalf F)
  rw [form_sub_law,form_barHalf_eq_diagonal,form_barHalf_eq_diagonal] at hh
  exact sub_nonneg.mp hh

theorem amount_mono (μ : ∀ a,SlotMeasure (X a)) (p q : ∀ a,MeanLetter → SlotMeasure (X a))
    (hμ : ∀ a,reservedCut.Positive (μ a)) (hp : ∀ a t,reservedCut.Positive (p a t))
    (hq : ∀ a t,reservedCut.Below (p a t) (q a t)) (f : J → Bool) (F : (∀ a,X a) → ℝ) (c : Family) :
    amount μ p f F c≤amount μ q f F c :=
  sum_le_sum fun τ _ => value_mono μ p q hμ hp hq f τ F

end MeanSupport
end Sarkozy.RecordInduction.Selected.Repair
