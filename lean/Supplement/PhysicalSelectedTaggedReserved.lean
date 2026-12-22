module

public import Supplement.PhysicalSelectedTaggedBound
import all Supplement.PhysicalSelectedTaggedTensors

/-! A colored word pays its selected record's own price at every marked
site and the full positive reserved background only at unmarked sites. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.RecordMixture
open Finset Sarkozy.TheoremC Sarkozy.Comparison Sarkozy.Structured Sarkozy.RecordExpansion
  Sarkozy.EnvelopeEnergiesPaper Sarkozy.DensityChain Sarkozy.EnvelopeInputs
open Classical
set_option maxRecDepth 4096
variable {J T : Type} [Fintype J] [DecidableEq J] [Fintype T] [Nonempty T] {X : J → Type}
variable [∀a,Fintype (X a)] [∀a,DecidableEq (X a)] [∀a,Nonempty (X a)]

noncomputable def inactiveWeight (b : J → ℝ) (o : J → Option T) :=
  ∏a,if (o a).isSome then 1 else b a

noncomputable def reservedWeight (p : J → T → ℝ) (b : J → ℝ) (o : J → Option T) :=
  partialWeight p o*inactiveWeight b o

omit [DecidableEq J] [Fintype T] [Nonempty T] in
theorem reserved_fill (p : J → T → ℝ) (b : J → ℝ) (c : J → T) (f : J → Bool) :
    reservedWeight p b (fill c f)=∏a,if f a then p a (c a) else b a := by
  rw [reservedWeight,price_fill,inactiveWeight,←prod_mul_distrib]
  apply prod_congr rfl
  intro a _
  cases he : f a <;> simp only [he,fill,Bool.false_eq_true,ite_false,ite_true,Option.isSome_some,Option.isSome_none,one_mul,mul_one]

omit [DecidableEq J] [Fintype T] [Nonempty T] [∀a,DecidableEq (X a)] [∀a,Nonempty (X a)] in
theorem scale_reserved (Q K : ∀a,T → SlotMeasure (X a)) (step bg : J → ℝ) (p : J → T → ℝ)
    (recover : ∀a t,p a t • Q a t=K a t) (o : J → Option T) :
    reservedWeight (fun a t=>mass (K a t)*step a) bg o=
      partialWeight p o*reservedWeight (fun a t=>mass (Q a t)*step a) bg o := by
  rw [reservedWeight,reservedWeight,scale_price Q K step p recover,mul_assoc]

theorem colored_reserved (N : ∀a,SlotMeasure (X a)) (F : (∀a,X a) → ℝ)
    (A E θ : ℝ) (cap step bg : J → ℝ) (s0 : ∀a,0 ≤ step a)
    (test : ∀(Q : ∀a,SlotMeasure (X a)) (p : J → ℝ), (∀a,IsPositiveRecord (Q a)) →
      (∀a,mass (Q a) ≤ cap a) → (∀a,RecordMoment (Q a) θ) →
      (∀a,0 ≤ p a) → (∀a,mass (Q a)*step a ≤ p a) →
      ∀S : Finset (J → Bool), (∀f∈S,∃a,f a=true) →
      (∑f∈S,|diagonalIntegral (tensorLaw (fun a=>if f a then Q a else N a)) F|) ≤
        A*(∑f∈S,∏a,if f a then p a else bg a)+E)
    (K : ∀a,T → SlotMeasure (X a)) (P : (J → Option T) → Prop)
    (nonempty : ∀o,P o → ∃a,(o a).isSome=true)
    (hK : ∀a t,IsPositiveRecord (K a t)) (hm : ∀a t,RecordMoment (K a t) θ)
    (hcap : ∀a,∑t,mass (K a t) ≤ cap a) :
    (∑o∈univ.filter P,|taggedEnergy K N F o|) ≤
      A*(∑o∈univ.filter P,reservedWeight (fun a t=>mass (K a t)*step a) bg o)+E := by
  let p (a : J) := probability (fun t=>mass (K a t))
  let Q (a : J) := raiseMass (K a)
  let q (a : J) (t : T) := mass (Q a t)*step a
  let val (o : J → Option T) := |taggedEnergy Q N F o|
  have pp (a : J) (t : T) : 0 ≤ p a t := probability_nonneg _ (fun j=>TheoremCBlock.ComparisonData.mass_nonneg_of_nonneg (hK a j).1) t
  have one (a : J) : ∑t,p a t=1 := sum_probability _
  have recover (a : J) (t : T) : p a t • Q a t=K a t := restore (K a) (hK a) t
  have facts (a : J) (t : T) := raised_facts (K a) (hK a) (hm a) t
  have qs (a : J) (t : T) : 0 ≤ q a t := mul_nonneg (TheoremCBlock.ComparisonData.mass_nonneg_of_nonneg (facts a t).1.1) (s0 a)
  have colored (c : J → T) : (∑f∈univ.filter (fun f=>P (fill c f)),val (fill c f))≤
      A*(∑f∈univ.filter (fun f=>P (fill c f)),reservedWeight q bg (fill c f))+E := by
    simp only [val,energy_fill,reserved_fill]
    apply test (fun a=>Q a (c a)) (fun a=>q a (c a)) (fun a=>(facts a (c a)).1)
      (fun a=>((facts a (c a)).2.2).trans (hcap a)) (fun a=>(facts a (c a)).2.1) (fun a=>qs a (c a)) (fun _=>le_rfl)
    intro f hf
    obtain ⟨a,on⟩ := nonempty _ (mem_filter.mp hf).2
    refine ⟨a,?_⟩
    cases ha : f a with
    | true => rfl
    | false => simp only [fill,ha,Bool.false_eq_true,ite_false,Option.isSome_none] at on
  have norm (o : J → Option T) : |taggedEnergy K N F o|=partialWeight p o*val o := by
    have eqK : taggedEnergy K N F o=partialWeight p o*taggedEnergy Q N F o := scale_energy Q K N F p recover o
    rw [eqK,abs_mul,abs_of_nonneg (positive_weight pp o)]
  calc
    _ = ∑o∈univ.filter P,partialWeight p o*val o := sum_congr rfl (fun o _=>norm o)
    _ ≤ A*(∑o∈univ.filter P,partialWeight p o*reservedWeight q bg o)+E := filtered_bound p pp one P val (reservedWeight q bg) A E colored
    _ = _ := by
      congr 2
      exact sum_congr rfl (fun o _=>(scale_reserved Q K step bg p recover o).symm)

end Sarkozy.RecordInduction.Selected.Repair.RecordMixture
