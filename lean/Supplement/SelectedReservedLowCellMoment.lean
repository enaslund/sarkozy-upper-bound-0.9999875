module

public import Supplement.SelectedReservedLowApprox

/-! Squared centred two-character correlations over one charged cell, off the diagonal. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Joint.Certificate
open Finset Sarkozy.FiveType Sarkozy.JointRows Sarkozy.JointRows.StarOps Sarkozy.Labellings
open LayerCycles (Y M allowed prev next)
open scoped BigOperators
variable {p : ℕ} [Fact p.Prime]

variable (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (moving : Target.MovingRoot)
    (b : Y p) (hb : Function.Injective (unc b))

include moving in
theorem cell_moment (i h : I) (t : ZMod p) (ht : t∈cellUnion (coord hp h3 W b hb)) :
    ∑v∈(allowed b h.1 h.2).erase t,(gam (coord hp h3 W b hb i) t v)^2 ≤ 757/1000 := by
  classical
  let ν := coord hp h3 W b hb
  let Q := allowed b i.1 i.2
  let H := allowed b h.1 h.2
  let a := b i.1 (prev i.2)
  let d := b i.1 (next i.2)
  let F := traces a d t
  let α := (p:ℝ)/(4*Q.card)
  have ha : a∈M b := mem_image_of_mem _ (mem_univ (i.1,prev i.2))
  have hd : d∈M b := mem_image_of_mem _ (mem_univ (i.1,next i.2))
  have ad : a≠d := fun e=>(by decide : ∀j : Fin 3,prev j≠next j) i.2 (congrArg Prod.snd (@hb (i.1,prev i.2) (i.1,next i.2) e))
  have out := outside_of_charged hp h3 W b hb t ht
  have T := trace_energy hp h3 W moving b hb h a d t ad (fun e=>out (e ▸ ha)) (fun e=>out (e ▸ hd))
  change ∑v∈H,F v^2 ≤ 7554/10000 at T
  have tr : ∑v∈H.erase t,F v^2 ≤ 7554/10000 :=
    (sum_le_sum_of_subset_of_nonneg (erase_subset t H) (fun v _ _=>sq_nonneg (F v))).trans T
  have pp : (0:ℝ)<p := by exact_mod_cast (Fact.out:p.Prime).pos
  have big : (10:ℝ)^14≤p := by exact_mod_cast hp
  have qc : (p:ℝ)/4-7≤(Q.card:ℝ) := (LayerCycles.allowed_card h3 W b hb i.1 i.2).1
  have qp : (0:ℝ)<Q.card := by linarith
  have ar : α≤1000001/1000000 := by dsimp only [α];rw [div_le_iff₀ (by positivity)];linarith only [qc,big]
  have aa : 0≤α := by dsimp only [α];positivity
  have rat := pow_le_pow_left₀ aa ar 2
  have pt (v : ZMod p) (hv : v∈H.erase t) : (gam (ν i) t v)^2 ≤ (1002/1000)*(F v)^2+1001*(125/(p:ℝ))^2 := by
    have vC : v∈cellUnion ν := mem_filter.mpr ⟨mem_univ _,h,(weight_active hp h3 W b hb h v).mpr (mem_of_mem_erase hv)⟩
    let x := gam (ν i) t v
    let e := x-α*F v
    have ap := gamma_approx hp h3 W b hb i t v ht vC (ne_of_mem_erase hv).symm
    change |e|≤125/(p:ℝ) at ap
    have e2 := pow_le_pow_left₀ (abs_nonneg e) ap 2
    rw [sq_abs] at e2
    have f2 := mul_le_mul_of_nonneg_right rat (sq_nonneg (F v))
    have q : x=α*F v+e := by dsimp only [e];ring
    change x^2≤_
    rw [q]
    nlinarith only [sq_nonneg (α*F v-1000*e), f2,e2,sq_nonneg (F v)]
  have summed := sum_le_sum pt
  change ∑v∈H.erase t,(gam (ν i) t v)^2≤_ at summed ⊢
  simp only [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul] at summed
  have size : ((H.erase t).card:ℝ)≤p := by exact_mod_cast (card_le_univ (H.erase t)).trans_eq (ZMod.card p)
  have err1 := mul_le_mul_of_nonneg_right size (show 0≤1001*(125/(p:ℝ))^2 by positivity)
  have err : (p:ℝ)*(1001*(125/(p:ℝ))^2)≤1/20000 := by
    rw [show (p:ℝ)*(1001*(125/(p:ℝ))^2)=15640625/(p:ℝ) by field_simp;ring,div_le_iff₀ pp]
    linarith
  linarith only [summed,tr,err1,err]

end Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Joint.Certificate
