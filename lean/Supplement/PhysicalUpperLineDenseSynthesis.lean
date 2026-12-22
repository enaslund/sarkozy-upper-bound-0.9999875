module

public import Supplement.PhysicalUpperLineDenseFrame

/-! The full physical star estimate and the two separate projected
feature bounds on the observed twelve labels of the LR and RL merge. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge
open Finset Sarkozy.SpectralC Sarkozy.SpectralD Sarkozy.SpectralD.StarMatrix Sarkozy.Labellings Sarkozy.PartV
open Sarkozy.RecordInduction.UpperPrime.EL.Observed (Observable)
open scoped BigOperators
def observedSites : Finset I := univ.filter (fun j => j.val<12)
instance decVisible {D : Finset (Finset I)} (O : Finset I) (a : Feat I D) : Decidable (Visible O a) := by
  cases a <;> unfold Visible <;> infer_instance

def seen (v : Fin 3) := univ.filter (fun a : Feat I (dictionary v) => Visible observedSites a)
def hidden (v : Fin 3) := univ.filter (fun a : Feat I (dictionary v) => ¬Visible observedSites a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem seen_card : ∀ v, (seen v).card=72 := by decide +kernel

theorem hidden_card (v : Fin 3) : (hidden v).card=(if isRL v then 210 else 126) := by
  have h := card_filter_add_card_filter_not (s:=(univ:Finset (Feat I (dictionary v)))) (Visible observedSites)
  change (seen v).card+(hidden v).card=_ at h
  rw [seen_card,card_univ,Fintype.card_sum,Fintype.card_fin,Fintype.card_coe] at h
  have q := (dictionary_sizes v).1
  by_cases b : isRL v <;> simp only [b,ite_true,Bool.false_eq_true,ite_false] at q ⊢ <;> omega

variable {p : ℕ} [Fact p.Prime] (v : Fin 3) (hn : (injLabellings (ZMod p) (G (isRL v))).Nonempty)

theorem full_forms (hp : P3≤p) (h3 : p%4=3) (w : WeilBound (ZMod p)) (g f : (I→ZMod p)→ℂ) :
    let D := dictionary v
    let μ := (halfLaw hn).weight
    let Γ := 1+((18+D.card-1:ℕ):ℝ)*gramPrice p
    let size := fun t : (I → ZMod p) → ℂ => Real.sqrt (∑ x,μ x*‖t x‖^2)
    let K := mixtureStars (p:=p) (data v false)
    ‖symBil μ (cent μ g) K (cent μ f)‖ ≤ rp p*(cap v false false:ℝ)*Γ*size g*size f ∧
    ‖skewBil μ (cent μ g) K (cent μ f)‖ ≤ rp p*(cap v false true:ℝ)*Γ*size g*size f := by
  intro D μ Γ size K
  have B : Synthesis (halfLaw hn) D Γ := by
    intro h hh
    have z := synthesis_on v hn (Function.Embedding.refl (Feat I D)) hp h3 w h hh
    simpa only [Function.Embedding.refl_apply,Fintype.card_sum,Fintype.card_fin,Fintype.card_coe,
      StarMatrix.featKer_eq_features,Γ] using z
  have nz := gramPrice_nonnegative p
  exact physical_forms h3 v hn (by dsimp only [Γ]; positivity) B g f

theorem visible_adjoint (hp : P3≤p) (h3 : p%4=3) (w : WeilBound (ZMod p)) (g : (I→ZMod p)→ℂ) :
    (∑ a∈seen v,l2sq (featAdj (halfLaw hn).weight (dictionary v) g a)) ≤
      frame (√((p:ℝ)⁻¹)) (p:ℝ)⁻¹ * (∑ x,(halfLaw hn).weight x*‖g x‖^2) := by
  let D := dictionary v
  let μ := (halfLaw hn).weight
  let J := seen v
  let e : J ↪ Feat I D := Function.Embedding.subtype _
  have size : Fintype.card J=72 := (Fintype.card_coe _).trans (seen_card v)
  let Γ := frame (√((p:ℝ)⁻¹)) (p:ℝ)⁻¹
  have F (h : J → ZMod p → ℂ) (hh : ∀ a,meanC (h a)=0) :=
    synthesis_on v hn e hp h3 w h hh
  have cast : (1+((Fintype.card J-1:ℕ):ℝ)*gramPrice p)=Γ := by
    rw [size]; exact frame_price hp
  simp only [cast] at F
  have g0 : 0≤Γ := by rw [←cast]; have := gramPrice_nonnegative p;positivity
  have adj := sum_l2sq_adj_le μ (halfLaw hn).nonneg (fun a : J => StarMatrix.featKer D (e a))
    (fun a : J => featAdj μ D g (e a)) g g0 (fun a=>meanC_featAdj μ D g (e a))
    (fun a h hh=>featKer_adjoint μ D g (e a) h hh) (by simpa only [StarMatrix.featKer_eq_features] using F)
  change (∑ a : J,l2sq (featAdj μ D g a.val)) ≤ Γ*_ at adj
  rw [sum_coe_sort J (fun a=>l2sq (featAdj μ D g a))] at adj
  exact adj

theorem hidden_adjoint_sum (hp : P3≤p) (h3 : p%4=3) (w : WeilBound (ZMod p)) (g : (I→ZMod p)→ℂ)
    (hg : Observable observedSites g) :
    let q := (p:ℝ)⁻¹
    let n := if isRL v then 210 else 126
    (∑ a∈hidden v,l2sq (featAdj (halfLaw hn).weight (dictionary v) g a)) ≤
      (hiddenSize n (√q) q)^2*(∑ x,(halfLaw hn).weight x*‖g x‖^2) := by
  have z := hidden_family (dictionary v) hp h3 w hn observedSites g hg (hidden v) (fun _ h=> (mem_filter.mp h).2)
  rw [hidden_card] at z
  let n : ℕ := if isRL v then 210 else 126
  have t : ((n:ℝ)*(p:ℝ)⁻¹*(pivotPrice p-1)/(1-(p:ℝ)⁻¹))=(n:ℝ)*hiddenUnit p := by unfold hiddenUnit pivotPrice;ring
  have h0 := mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (unit_nonnegative hp)
  change _ ≤ (√((n:ℝ)*(p:ℝ)⁻¹*(pivotPrice p-1)/(1-(p:ℝ)⁻¹)))^2*_
  rw [t,Real.sq_sqrt h0]
  exact z

end Sarkozy.RecordInduction.UpperRepair.DenseMerge
