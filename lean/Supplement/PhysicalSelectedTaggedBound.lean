module

public import Supplement.PhysicalSelectedTaggedTensors

/-! Finite probability argument lifting a mask estimate to an estimate on
an arbitrary chosen family of colored words, with the same additive error. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.RecordMixture

open Finset Sarkozy.TheoremC Sarkozy.Comparison Sarkozy.Structured Sarkozy.RecordExpansion
  Sarkozy.EnvelopeEnergiesPaper Sarkozy.DensityChain Sarkozy.EnvelopeInputs
open Classical
set_option maxRecDepth 4096
variable {J T : Type} [Fintype J] [DecidableEq J] [Fintype T] [Nonempty T] {X : J → Type}
variable [∀a,Fintype (X a)] [∀a,DecidableEq (X a)] [∀a,Nonempty (X a)]

theorem colored_gram (N M : ∀a,SlotMeasure (X a)) (F : (∀a,X a) → ℝ)
    (A E θ : ℝ) (cap step : J → ℝ) (s0 : ∀a,0 ≤ step a)
    (test : ∀(Q : ∀a,SlotMeasure (X a)) (p : J → ℝ), (∀a,IsPositiveRecord (Q a)) →
      (∀a,mass (Q a) ≤ cap a) → (∀a,RecordMoment (Q a) θ) →
      (∀a,0 ≤ p a) → (∀a,mass (Q a)*step a ≤ p a) →
      ∀S : Finset (J → Bool), (∑f∈S,|diagonalIntegral (tensorLaw (fun a=>if f a then Q a else N a)) F-
        diagonalIntegral (tensorLaw (fun a=>if f a then Q a else M a)) F|) ≤
        A*(∑f∈S,∏a,if f a then p a else 1)+E)
    (K : ∀a,T → SlotMeasure (X a)) (P : (J → Option T) → Prop)
    (hK : ∀a t,IsPositiveRecord (K a t)) (hm : ∀a t,RecordMoment (K a t) θ)
    (hcap : ∀a,∑t,mass (K a t) ≤ cap a) :
    (∑o∈univ.filter P,|taggedEnergy K N F o-taggedEnergy K M F o|) ≤
      A*(∑o∈univ.filter P,partialWeight (fun a t=>mass (K a t)*step a) o)+E := by
  let p (a : J) := probability (fun t=>mass (K a t))
  let Q (a : J) := raiseMass (K a)
  let q (a : J) (t : T) := mass (Q a t)*step a
  let err (o : J → Option T) := |taggedEnergy Q N F o-taggedEnergy Q M F o|
  have pp (a : J) (t : T) : 0 ≤ p a t := probability_nonneg _ (fun j=>TheoremCBlock.ComparisonData.mass_nonneg_of_nonneg (hK a j).1) t
  have one (a : J) : ∑t,p a t=1 := sum_probability _
  have recover (a : J) (t : T) : p a t • Q a t=K a t := restore (K a) (hK a) t
  have facts (a : J) (t : T) := raised_facts (K a) (hK a) (hm a) t
  have qs (a : J) (t : T) : 0 ≤ q a t := mul_nonneg (TheoremCBlock.ComparisonData.mass_nonneg_of_nonneg (facts a t).1.1) (s0 a)
  have colored (c : J → T) : (∑f∈univ.filter (fun f=>P (fill c f)),err (fill c f))≤
      A*(∑f∈univ.filter (fun f=>P (fill c f)),partialWeight q (fill c f))+E := by
    simp only [err,energy_fill,price_fill]
    exact test (fun a=>Q a (c a)) (fun a=>q a (c a)) (fun a=>(facts a (c a)).1)
      (fun a=>((facts a (c a)).2.2).trans (hcap a)) (fun a=>(facts a (c a)).2.1) (fun a=>qs a (c a)) (fun _=>le_rfl) _
  calc
    _ = ∑o∈univ.filter P,partialWeight p o*err o := sum_congr rfl (fun o _=>scale_error Q K N M F p pp recover o)
    _ ≤ A*(∑o∈univ.filter P,partialWeight p o*partialWeight q o)+E := filtered_bound p pp one P err (partialWeight q) A E colored
    _ = _ := by
      congr 2
      exact sum_congr rfl (fun o _=>(scale_price Q K step p recover o).symm)

end Sarkozy.RecordInduction.Selected.Repair.RecordMixture
