module

public import Supplement.PhysicalSelectedTaggedMasks

/-! Exact factorization of the diagonal energy and the conductor price
under independent rescaling of the spectator chosen at each marked site. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.RecordMixture

open Finset Sarkozy.TheoremC Sarkozy.Structured Sarkozy.RecordExpansion
open Classical
set_option maxRecDepth 8192

variable {J T : Type} [Fintype J] [DecidableEq J] [Fintype T] {X : J → Type}
variable [∀a,Fintype (X a)] [∀a,DecidableEq (X a)]

noncomputable def taggedEntry (Q : ∀a,T → SlotMeasure (X a)) (bg : ∀a,SlotMeasure (X a))
    (o : J → Option T) (a : J) : SlotMeasure (X a) :=
  match o a with | none => bg a | some t => Q a t

noncomputable def taggedEnergy (Q : ∀a,T → SlotMeasure (X a)) (bg : ∀a,SlotMeasure (X a))
    (F : (∀a,X a) → ℝ) (o : J → Option T) :=
  diagonalIntegral (tensorLaw (taggedEntry Q bg o)) F

omit [Fintype T] in
theorem energy_fill (Q : ∀a,T → SlotMeasure (X a)) (bg : ∀a,SlotMeasure (X a)) (F : (∀a,X a) → ℝ)
    (c : J → T) (f : J → Bool) : taggedEnergy Q bg F (fill c f)=
    diagonalIntegral (tensorLaw (fun a=>if f a then Q a (c a) else bg a)) F := by
  apply congrArg (fun v => diagonalIntegral (tensorLaw v) F)
  funext a
  cases h : f a <;> simp only [taggedEntry,fill,h,Bool.false_eq_true,ite_false,ite_true]

omit [Fintype T] [DecidableEq J] in
theorem price_fill (p : J → T → ℝ) (c : J → T) (f : J → Bool) :
    partialWeight p (fill c f)=∏a,if f a then p a (c a) else 1 := by
  apply prod_congr rfl
  intro a _
  cases h : f a <;> simp only [fill,h,Bool.false_eq_true,ite_false,ite_true]

omit [Fintype T] [DecidableEq J] in
private theorem positive_weight {p : J → T → ℝ} (hp : ∀a t,0 ≤ p a t) (o : J → Option T) : 0 ≤ partialWeight p o :=
  prod_nonneg fun a _ => by cases h : o a <;> first | exact zero_le_one | exact hp _ _

omit [Fintype T] in
private theorem scale_energy (Q K : ∀a,T → SlotMeasure (X a)) (bg : ∀a,SlotMeasure (X a)) (F : (∀a,X a) → ℝ)
    (p : J → T → ℝ) (recover : ∀a t,p a t • Q a t=K a t) (o : J → Option T) :
    taggedEnergy K bg F o=partialWeight p o*taggedEnergy Q bg F o := by
  let v (a : J) : ℝ := match o a with | none=>1 | some t=>p a t
  have site (a : J) : taggedEntry K bg o a=v a • taggedEntry Q bg o a := by
    cases h : o a with
    | none => simp only [v,taggedEntry,h,one_smul]
    | some t => simpa only [v,taggedEntry,h] using (recover a t).symm
  unfold taggedEnergy
  rw [funext site,tensorLaw_smul]
  rfl

omit [Fintype T] in
theorem scale_error (Q K : ∀a,T → SlotMeasure (X a)) (N M : ∀a,SlotMeasure (X a)) (F : (∀a,X a) → ℝ)
    (p : J → T → ℝ) (p0 : ∀a t,0 ≤ p a t) (recover : ∀a t,p a t • Q a t=K a t) (o : J → Option T) :
    |taggedEnergy K N F o-taggedEnergy K M F o|=
      partialWeight p o*|taggedEnergy Q N F o-taggedEnergy Q M F o| := by
  rw [scale_energy Q K N F p recover,scale_energy Q K M F p recover,←mul_sub,abs_mul,abs_of_nonneg (positive_weight p0 o)]

omit [Fintype T] [DecidableEq J] [∀a,DecidableEq (X a)] in
theorem scale_price (Q K : ∀a,T → SlotMeasure (X a)) (q : J → ℝ) (p : J → T → ℝ)
    (recover : ∀a t,p a t • Q a t=K a t) (o : J → Option T) :
    partialWeight (fun a t=>mass (K a t)*q a) o=
      partialWeight p o*partialWeight (fun a t=>mass (Q a t)*q a) o := by
  unfold partialWeight
  rw [←prod_mul_distrib]
  apply prod_congr rfl
  intro a _
  cases h : o a with
  | none => simp
  | some t =>
    have scalar : p a t*mass (Q a t)=mass (K a t) := congrArg mass (recover a t)
    change mass (K a t)*q a=p a t*(mass (Q a t)*q a)
    rw [←scalar,mul_assoc]

end Sarkozy.RecordInduction.Selected.Repair.RecordMixture
