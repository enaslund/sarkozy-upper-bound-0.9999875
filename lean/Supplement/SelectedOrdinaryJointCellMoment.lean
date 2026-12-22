module

public import Supplement.SelectedOrdinaryJointGamma
public import Supplement.SelectedOrdinaryJointMask
public import Supplement.SelectedReservedLowMaskMoment

/-! Six four-pin cells cost at most 7.2 in the off-diagonal squared covariance
moment. The diagonal adds one, leaving room for quadratic-arm weight three. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Trace
open Finset Sarkozy.Labellings Sarkozy.FiveType Sarkozy.JointRows Sarkozy.JointRows.StarOps
variable {p : ℕ} [Fact p.Prime]

theorem cell_moment_base (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (moving : Target.MovingRoot) {b : Flat p}
    (hb : Function.Injective b) (i j : I) {t : ZMod p} (ht : t∈Mask.region b) :
    ∑v∈(A b j).erase t,(gam (Base.sites hp W hb i) t v)^2 ≤ 6/5 := by
  let ν := Base.sites hp W hb i
  let F := score (root hb i) (w hb i) t
  let α := (p:ℝ)/(16*((A b i).card:ℝ))
  have pos : 0<((A b i).card:ℝ) := Nat.cast_pos.mpr (Base.positive hp W hb i).card_pos
  have pp : 0<(p:ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have a0 : 0≤α := by positivity
  have a1 : α≤1003/1000 := by
    rw [div_le_iff₀ (by positivity : 0<16*((A b i).card:ℝ))]
    have h := Base.size hp W hb i
    norm_num only [κ,c] at h
    linarith only [h,pos]
  have t0 := Mask.region_outside ht
  have raw := score_energy_raw (by omega) moving hb i j t t0 (Base.positive hp W hb j)
  have rate : 1/√(p:ℝ)≤1/10^7 := by simpa only [one_div] using Base.rate hp
  have price : (15+(2:ℝ)^4*6000*(1/√(p:ℝ))*15^2)/16≤27/25 := by linarith only [rate]
  have restricted : ∑v∈(A b j).erase t,F v^2≤27/25 :=
    (sum_le_sum_of_subset_of_nonneg (erase_subset t _) (fun v _ _=>sq_nonneg _)).trans (raw.trans price)
  have point (v : ZMod p) (hv : v∈(A b j).erase t) :
      (gam ν t v)^2 ≤ 11/10*(F v)^2+101*(11000/(p:ℝ))^2 := by
    let x := gam ν t v
    let e := x-α*F v
    have v0 : v∉M b := (mem_filter.mp (mem_of_mem_erase hv)).2.1
    have ap : |e|≤11000/(p:ℝ) := gamma_approx_base hp h3 W hb i t v t0 v0 (ne_of_mem_erase hv).symm
    have e2 := pow_le_pow_left₀ (abs_nonneg e) ap 2
    rw [sq_abs] at e2
    have f2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ a0 a1 2) (sq_nonneg (F v))
    have q : x=α*F v+e := by dsimp only [e];ring
    change x^2≤_
    rw [q]
    nlinarith only [sq_nonneg (α*F v-100*e),f2,e2,sq_nonneg (F v)]
  have sum := sum_le_sum point
  simp only [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul] at sum
  have Base.size : (((A b j).erase t).card:ℝ)≤p := by exact_mod_cast (card_le_univ _).trans_eq (ZMod.card p)
  have E := mul_le_mul_of_nonneg_right Base.size (show 0≤101*(11000/(p:ℝ))^2 by positivity)
  have err : (p:ℝ)*(101*(11000/(p:ℝ))^2)≤1/1000 := by
    rw [show (p:ℝ)*(101*(11000/(p:ℝ))^2)=12221000000/(p:ℝ) by field_simp;ring,div_le_iff₀ pp]
    linarith only [show (10:ℝ)^14≤p by exact_mod_cast hp]
  change ∑v∈(A b j).erase t,(gam ν t v)^2≤_
  linarith only [sum,restricted,E,err]

theorem off_region_base (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (moving : Target.MovingRoot)
    {b : Flat p} (hb : Function.Injective b) (i : I) {t : ZMod p} (ht : t∈Mask.region b) :
    ∑v∈(Mask.region b).erase t,(gam (Base.sites hp W hb i) t v)^2 ≤ 36/5 := by
  let f (v : ZMod p) := (gam (Base.sites hp W hb i) t v)^2
  change ∑v∈(Mask.region b).erase t,f v≤_
  simp only [Mask.region,erase_biUnion]
  apply (LayerFold.Joint.Certificate.Low.sum_union_bound univ _ f (fun v=>sq_nonneg _)).trans
  apply (sum_le_sum (s:=univ) (fun j _=>cell_moment_base hp h3 W moving hb i (Mask.rep j) ht)).trans
  norm_num

theorem region_row_base (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (moving : Target.MovingRoot)
    {b : Flat p} (hb : Function.Injective b) (i j : I) {t : ZMod p} (ht : t∈Mask.region b) :
    ∑v∈Mask.region b,|gam (Base.sites hp W hb i) t v*gam (Base.sites hp W hb j) t v| ≤ 9 := by
  let a := gam (Base.sites hp W hb i) t
  let c := gam (Base.sites hp W hb j) t
  have H := off_region_base hp h3 W moving hb i ht
  have N := off_region_base hp h3 W moving hb j ht
  change ∑v∈(Mask.region b).erase t,a v^2≤_ at H
  change ∑v∈(Mask.region b).erase t,c v^2≤_ at N
  have cross (v : ZMod p) : |a v*c v|≤(a v^2+c v^2)/2 := by
    rw [abs_mul];nlinarith only [sq_nonneg (|a v|-|c v|),sq_abs (a v),sq_abs (c v)]
  have tot := sum_le_sum (s:=(Mask.region b).erase t) (fun v _=>cross v)
  rw [←Finset.sum_div,sum_add_distrib] at tot
  have diag : |a t*c t|≤1 := by
    have h := mul_le_mul (gam_self_le_one (Base.sites hp W hb i) t) (gam_self_le_one (Base.sites hp W hb j) t)
      (gam_self_nonneg _ _) (by norm_num)
    rw [abs_of_nonneg (mul_nonneg (gam_self_nonneg _ _) (gam_self_nonneg _ _))]
    exact h.trans_eq (by ring)
  have full := sum_erase_add (Mask.region b) (fun v=>|a v*c v|) ht
  change ∑v∈Mask.region b,|a v*c v|≤_
  linarith only [H,N,tot,diag,full]

theorem cell_moment (hp : cutoff≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (moving : Target.MovingRoot) {b : Flat p}
    (hb : Function.Injective b) (i j : I) {t : ZMod p} (ht : t∈Mask.region b) :
    ∑v∈(A b j).erase t,(gam (sites hp W hb i) t v)^2 ≤ 6/5 := by

  exact cell_moment_base (small hp) h3 W moving hb i j ht

theorem off_region (hp : cutoff≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (moving : Target.MovingRoot)
    {b : Flat p} (hb : Function.Injective b) (i : I) {t : ZMod p} (ht : t∈Mask.region b) :
    ∑v∈(Mask.region b).erase t,(gam (sites hp W hb i) t v)^2 ≤ 36/5 := by

  exact off_region_base (small hp) h3 W moving hb i ht

theorem region_row (hp : cutoff≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (moving : Target.MovingRoot)
    {b : Flat p} (hb : Function.Injective b) (i j : I) {t : ZMod p} (ht : t∈Mask.region b) :
    ∑v∈Mask.region b,|gam (sites hp W hb i) t v*gam (sites hp W hb j) t v| ≤ 9 := by

  exact region_row_base (small hp) h3 W moving hb i j ht


end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Trace
