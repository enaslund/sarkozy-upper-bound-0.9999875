module

public import Supplement.SelectedOrdinaryLayerBaseChange

/-! The matching row has only four new signs per site. Its pointwise
matching-law change therefore costs less than half a percent in norm. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Base
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.Labellings
  Sarkozy.JointRows Sarkozy.ExtractionK Sarkozy.Peyre
open PinnedSites (fixed augmented)
variable {p : ℕ} [Fact p.Prime]

theorem match_new (hp : 10^14≤p) (W : WeilBound (ZMod p)) {b x : Flat p} (hb : Function.Injective b)
    (hx : x∈S b) (s : Sign) (hs : ∀i j,s i j=0 ∨ s i j=1 ∨ s i j= -1) (hd : ∀j,(pinNY s j).card≤4) (j : I) :
    let d := pinCount (pins b) j
    let k := (pinNY s j).card
    |(2:ℝ)^(d+k)*((D b x s j).card:ℝ)-p|≤650*√(p:ℝ) := by
  intro d k
  have big := sqrt_floor hp
  have H := PinnedSites.graded W (fixed (M b) x) (augmented (M b) (pins b) x s)
    (PinnedSites.augmented_signs hx (pin_signs hb) s hs) (PinnedSites.augmented_mem s) j
  rw [PinnedSites.count hx (pin_mem b)] at H
  have dmax : d+k≤8 := Nat.add_le_add (pin_degree hb j).le (hd j)
  have major (m : ℕ) (h : m≤8) : gradedA m≤642 ∧ gradedB m≤127 ∧ (2:ℝ)^m≤824 := by
    interval_cases m <;> norm_num [gradedA,gradedB]
  have a := major (d+k) dmax
  have z : ((fixed (M b) x).card:ℝ)≤24 := by
    exact_mod_cast ((card_union_le ..).trans (Nat.add_le_add (cap b) (card_image_le.trans (by decide : (univ:Finset I).card≤12))))
  have price := mul_le_mul a.2.2 z (Nat.cast_nonneg _) (by norm_num)
  change |(2:ℝ)^(d+k)*((D b x s j).card:ℝ)-p|≤_ at H
  linarith only [H,a.2.1,price,big,mul_le_mul_of_nonneg_right a.1 (Real.sqrt_nonneg (p:ℝ))]

set_option maxHeartbeats 3000000 in
theorem match_columns (hp : 10^14≤p) (W : WeilBound (ZMod p)) {b x : Flat p} (hb : Function.Injective b)
    (hx : x∈S b) (s : Sign) (hs : ∀i j,s i j=0 ∨ s i j=1 ∨ s i j= -1) (hd : ∀j,(pinNY s j).card≤4) (j : I) :
    (p:ℝ)/257≤(D b x s j).card ∧ |ratio b x s j-1|≤700*(√(p:ℝ))⁻¹ := by
  let d := pinCount (pins b) j
  let k := (pinNY s j).card
  let a := ((A b j).card:ℝ)
  let v := ((D b x s j).card:ℝ)
  let R := √(p:ℝ)
  have big : (10:ℝ)^7≤R := sqrt_floor hp
  have R0 : 0<R := by linarith only [big]
  have sq : R*R=(p:ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have rv := mul_le_mul_of_nonneg_right big R0.le
  have old := abs_le.mp (old_counts W hb j)
  have de : d=4 := pin_degree hb j
  rw [show (16:ℝ)=2^d by rw [de];norm_num] at old
  have new := abs_le.mp (match_new hp W hb hx s hs hd j)
  change -(10*R+199)≤2^d*a-(p:ℝ) ∧ 2^d*a-(p:ℝ)≤10*R+199 at old
  change -(650*R)≤2^(d+k)*v-(p:ℝ) ∧ 2^(d+k)*v-(p:ℝ)≤650*R at new
  have dmax : d+k≤8 := Nat.add_le_add (pin_degree hb j).le (hd j)
  have low := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) dmax) (show 0≤v from Nat.cast_nonneg _)
  have a0 : 0<a := Nat.cast_pos.mpr (positive hp W hb j).card_pos
  have scale : 0<(2:ℝ)^d := pow_pos (by norm_num) _
  constructor
  · change (p:ℝ)/257≤v
    linarith only [low,new.1,rv,sq]
  change |2^k*v/a-1|≤700*R⁻¹
  rw [div_sub_one a0.ne',abs_div,abs_of_pos a0,div_le_iff₀ a0,←div_eq_mul_inv,div_mul_eq_mul_div,le_div_iff₀ R0]
  apply (le_of_mul_le_mul_left (a:=2^d) _ scale)
  have both : (2:ℝ)^d*|2^k*v-a|≤650*R+(10*R+199) := by
    rw [←abs_of_pos scale,←abs_mul,show (2:ℝ)^d*(2^k*v-a)=(2^(d+k)*v-p)-(2^d*a-p) by rw [pow_add];ring]
    apply (abs_sub ..).trans
    exact add_le_add (abs_le.mpr new) (abs_le.mpr old)
  nlinarith only [mul_le_mul_of_nonneg_right both R0.le,old.1,sq,rv,big]

private theorem match_product_dev (u : I→ℝ) {z : ℝ} (z0 : 0≤z) (z1 : z≤1/1000)
    (h : ∀i,|u i-1|≤z) (L : Finset (I)) : |∏i∈L,u i - 1|≤24*z := by
  have H := Star.abs_prod_one_add_sub_one_le L (fun i=>u i-1) (β:=z) (fun i _=>h i)
  simp only [add_sub_cancel] at H
  have d := pow_le_pow_right₀ (by linarith : 1≤1+z) (show L.card≤12 from (card_le_univ _).trans_eq (by decide))
  have t := one_add_pow_le z0 12 (by push_cast;linarith only [z1])
  push_cast at t
  linarith only [H,d,t]

theorem match_point_of_degrees (hp : 10^14≤p) (W : WeilBound (ZMod p)) {b x : Flat p} (hb : Function.Injective b)
    (hx : x∈S b) (s : Sign) (hs : ∀i j,s i j=0 ∨ s i j=1 ∨ s i j= -1) (hd : ∀j,(pinNY s j).card≤4)
    (he : (Coll.pairSet s).card=∑j,(pinNY s j).card) :
    |kone (law hp W hb) (Coll.rawKer s) x-1|≤17000*(√(p:ℝ))⁻¹ := by
  let u := ratio b x s
  let r := (√(p:ℝ))⁻¹
  have r0 : 0≤r := by positivity
  have r1 : r≤1/10^7 := rate hp
  have f : (p:ℝ)⁻¹=r^2 := by rw [inv_pow,Real.sq_sqrt (Nat.cast_nonneg p)]
  have h := hard_of_degrees hp W hb hx s hs (fun j=>(hd j).trans (by decide)) he
  rw [div_eq_mul_inv,f] at h
  have d := match_product_dev u (show 0≤700*r by positivity) (by linarith only [r1]) (fun j=>(match_columns hp W hb hx s hs hd j).2) univ
  have a := abs_sub_le (kone (law hp W hb) (Coll.rawKer s) x) (∏j,u j) 1
  nlinarith only [a,h,d,mul_le_mul_of_nonneg_right r1 r0,r0]

theorem match_point (hp : 10^14≤p) (W : WeilBound (ZMod p)) {b x : Flat p} (hb : Function.Injective b) (hx : x∈S b) :
    |kone (law hp W hb) (Coll.rawKer matchSign) x-1|≤17000*(√(p:ℝ))⁻¹ := by
  apply match_point_of_degrees hp W hb hx _ (signs false)
  · intro j;rw [degrees];decide
  · decide +kernel

theorem matching_norm_tight (hp : 10^14≤p) (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b)
    (P : FiniteLaw (Flat p×Flat p)) (H : FlatPair P b matchSign) (f : Flat p→ℝ) :
    nrm (law hp W hb) f≤(251/250)*nrm (Thin.left P) f := by
  apply matching_norm_of_ratio hp W hb (17000*(√(p:ℝ))⁻¹) _ (by positivity) (by norm_num)
    (fun _ hx=>match_point hp W hb hx) _ P H f
  linarith only [rate hp]

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Base
