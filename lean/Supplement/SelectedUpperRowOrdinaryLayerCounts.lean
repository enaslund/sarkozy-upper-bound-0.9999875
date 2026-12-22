module

public import Supplement.SelectedUpperRowOrdinaryLayerCells

/-! A row mass is a ratio of two strict pin-box counts. Every column
has four middle constraints and at most six further exterior constraints. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.Labellings
  Sarkozy.JointRows Sarkozy.ExtractionK Sarkozy.Peyre
open PinnedSites (fixed augmented)
variable {p : ℕ} [Fact p.Prime]

abbrev D (b x : Flat p) (s : Sign) := pinAllowed (fixed (M b) x) (augmented (M b) (pins b) x s)
noncomputable def ratio (b x : Flat p) (s : Sign) (j : I) : ℝ :=
    2^(pinNY s j).card*((D b x s j).card:ℝ)/(A b j).card

theorem new_counts_of_degrees (hp : cutoff≤p) (W : WeilBound (ZMod p)) {b x : Flat p} (hb : Function.Injective b)
    (hx : x∈S b) (s : Sign) (hs : ∀i j,s i j=0 ∨ s i j=1 ∨ s i j= -1) (hd : ∀j,(pinNY s j).card≤6) (j : I) :
    let d := pinCount (pins b) j
    let k := (pinNY s j).card
    |(2:ℝ)^(d+k)*((D b x s j).card:ℝ)-p|≤3600*√(p:ℝ) := by
  intro d k
  have big := sqrt_floor hp
  have H := PinnedSites.graded W (fixed (M b) x) (augmented (M b) (pins b) x s)
    (PinnedSites.augmented_signs hx (pin_signs hb) s hs) (PinnedSites.augmented_mem s) j
  rw [PinnedSites.count hx (pin_mem b)] at H
  have dmax : d+k≤10 := Nat.add_le_add (pin_degree hb j).le (hd j)
  have major (m : ℕ) (h : m≤10) : gradedA m≤3586 ∧ gradedB m≤511 ∧ (2:ℝ)^m≤1024 := by
    interval_cases m <;> norm_num [gradedA,gradedB]
  have a := major (d+k) dmax
  have z : ((fixed (M b) x).card:ℝ)≤24 := by
    exact_mod_cast ((card_union_le ..).trans (Nat.add_le_add (cap b) (card_image_le.trans (by decide : (univ:Finset I).card≤12))))
  have price := mul_le_mul a.2.2 z (Nat.cast_nonneg _) (by norm_num)
  change |(2:ℝ)^(d+k)*((D b x s j).card:ℝ)-p|≤_ at H
  linarith only [H,a.2.1,price,big,mul_le_mul_of_nonneg_right a.1 (Real.sqrt_nonneg (p:ℝ))]

set_option maxHeartbeats 3000000 in
theorem column_counts_of_degrees (hp : cutoff≤p) (W : WeilBound (ZMod p)) {b x : Flat p} (hb : Function.Injective b)
    (hx : x∈S b) (s : Sign) (hs : ∀i j,s i j=0 ∨ s i j=1 ∨ s i j= -1) (hd : ∀j,(pinNY s j).card≤6) (j : I) :
    (p:ℝ)/1025≤(D b x s j).card ∧ |ratio b x s j-1|≤4000*(√(p:ℝ))⁻¹ := by
  let d := pinCount (pins b) j
  let k := (pinNY s j).card
  let a := ((A b j).card:ℝ)
  let v := ((D b x s j).card:ℝ)
  let R := √(p:ℝ)
  have big : (10:ℝ)^30≤R := sqrt_floor hp
  have R0 : 0<R := by linarith only [big]
  have sq : R*R=(p:ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have rv := mul_le_mul_of_nonneg_right big R0.le
  have old := abs_le.mp (old_counts W hb j)
  have de : d=4 := pin_degree hb j
  rw [show (16:ℝ)=2^d by rw [de];norm_num] at old
  have new := abs_le.mp (new_counts_of_degrees hp W hb hx s hs hd j)
  change -(10*R+199)≤2^d*a-(p:ℝ) ∧ 2^d*a-(p:ℝ)≤10*R+199 at old
  change -(3600*R)≤2^(d+k)*v-(p:ℝ) ∧ 2^(d+k)*v-(p:ℝ)≤3600*R at new
  have dmax : d+k≤10 := Nat.add_le_add (pin_degree hb j).le (hd j)
  have low := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) dmax) (show 0≤v from Nat.cast_nonneg _)
  have a0 : 0<a := Nat.cast_pos.mpr (positive hp W hb j).card_pos
  have scale : 0<(2:ℝ)^d := pow_pos (by norm_num) _
  constructor
  · change (p:ℝ)/1025≤v
    linarith only [low,new.1,rv,sq]
  change |2^k*v/a-1|≤4000*R⁻¹
  rw [div_sub_one a0.ne',abs_div,abs_of_pos a0,div_le_iff₀ a0,←div_eq_mul_inv,div_mul_eq_mul_div,le_div_iff₀ R0]
  apply (le_of_mul_le_mul_left (a:=2^d) _ scale)
  have both : (2:ℝ)^d*|2^k*v-a|≤3600*R+(10*R+199) := by
    rw [←abs_of_pos scale,←abs_mul,show (2:ℝ)^d*(2^k*v-a)=(2^(d+k)*v-p)-(2^d*a-p) by rw [pow_add];ring]
    apply (abs_sub ..).trans
    exact add_le_add (abs_le.mpr new) (abs_le.mpr old)
  nlinarith only [mul_le_mul_of_nonneg_right both R0.le,old.1,sq,rv,big]

theorem fraction_bounds (A : I→Finset (ZMod p)) (hA : ∀ j,(p:ℝ)/1025≤(A j).card) :
    (1-67650/(p:ℝ))*volume A ≤ (Coll.strictSet A).card ∧
    ((Coll.strictSet A).card:ℝ) ≤ volume A := by
  have p0 : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  have pos (i : I) : 0<((A i).card:ℝ) := (div_pos p0 (by norm_num)).trans_le (hA i)
  let w := fun i=>Coll.unifOn (A i) (card_pos.mp (by exact_mod_cast pos i))
  let lam := FiniteLaw.pi w
  have h := Cuts.prob_injective_ge w (κ:=1025) (fun i t=>by
    change (if t∈A i then ((A i).card:ℝ)⁻¹ else 0)≤_
    rw [ZMod.card]
    split <;> first | positivity | (rw [←one_div,div_le_div_iff₀ (pos i) p0];linarith only [hA i]))
  have eq := strict_fraction A (fun i=>card_pos.mp (by exact_mod_cast pos i))
  change prob lam Function.Injective*volume A=_ at eq
  have n : (Fintype.card (I)).choose 2=66 := by decide
  rw [n,ZMod.card] at h
  change _ ≤ prob lam Function.Injective at h
  have v0 : 0≤volume A := prod_nonneg fun _ _=>Nat.cast_nonneg _
  rw [←eq]
  refine ⟨mul_le_mul_of_nonneg_right (by convert h using 1; ring) v0,?_⟩
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (Cuts.prob_le_one' lam Function.Injective) v0

private theorem product_dev (u : I→ℝ) {z : ℝ} (z0 : 0≤z) (z1 : z≤1/1000)
    (h : ∀i,|u i-1|≤z) (L : Finset (I)) : |∏i∈L,u i - 1|≤24*z := by
  have H := Star.abs_prod_one_add_sub_one_le L (fun i=>u i-1) (β:=z) (fun i _=>h i)
  simp only [add_sub_cancel] at H
  have d := pow_le_pow_right₀ (by linarith : 1≤1+z) (show L.card≤12 from (card_le_univ _).trans_eq (by decide))
  have t := one_add_pow_le z0 12 (by push_cast;linarith only [z1])
  push_cast at t
  linarith only [H,d,t]

private theorem strict_prod {v w a d U f : ℝ} (v0 : 0<v) (w0 : 0<w)
    (f0 : 0≤f) (f1 : f≤1/1000) (u0 : 0≤U) (u1 : U≤1001/1000)
    (aB : (1-f)*v≤a ∧ a≤v) (dB : (1-f)*w≤d ∧ d≤w) :
    |U*(d/w)/(a/v)-U|≤(101/100)*f := by
  have ha := (le_div_iff₀ v0).mpr aB.1
  have hb : a/v≤1 := (div_le_iff₀ v0).mpr (by simpa only [one_mul] using aB.2)
  have hc := (le_div_iff₀ w0).mpr dB.1
  have hd : d/w≤1 := (div_le_iff₀ w0).mpr (by simpa only [one_mul] using dB.2)
  have pos : 0<a/v := by linarith
  have den : 999/1000≤a/v := by linarith
  have sub : |d/w-a/v|≤f := abs_le.mpr ⟨by linarith,by linarith⟩
  rw [show U*(d/w)/(a/v)-U=U*(d/w-a/v)/(a/v) by rw [eq_div_iff pos.ne',sub_mul,div_mul_cancel₀ _ pos.ne'];ring,
    abs_div,abs_mul,abs_of_nonneg u0,abs_of_pos pos,div_le_iff₀ pos]
  have b := mul_le_mul u1 sub (abs_nonneg _) (by norm_num)
  linarith only [b,mul_le_mul_of_nonneg_left den (mul_nonneg (by norm_num : (0:ℝ)≤101/100) f0),f0]

private theorem cancel_boxes {v w a d c : ℝ} (v0 : v≠0) (w0 : w≠0) (a0 : a≠0) :
    c*d/a=(c*w/v)*(d/w)/(a/v) := by field_simp

theorem hard_of_degrees (hp : cutoff≤p) (W : WeilBound (ZMod p)) {b x : Flat p} (hb : Function.Injective b)
    (hx : x∈S b) (s : Sign) (hs : ∀i j,s i j=0 ∨ s i j=1 ∨ s i j= -1) (hd : ∀j,(pinNY s j).card≤6)
    (he : (Coll.pairSet s).card=∑j,(pinNY s j).card) :
    |kone (law hp W hb) (Coll.rawKer s) x-∏j,ratio b x s j|≤100000/(p:ℝ) := by
  let μ := law hp W hb
  let u := ratio b x s
  let V := volume (A b)
  let Z := volume (D b x s)
  let r := (√(p:ℝ))⁻¹
  have r0 : 0≤r := by positivity
  have r1 : r≤1/10^30 := rate hp
  have p0 : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  have ca (j : I) : (p:ℝ)/1025≤(A b j).card := by have H := size hp W hb j; norm_num [κ,c] at H;linarith only [H,Nat.cast_nonneg (α:=ℝ) (A b j).card]
  have cd (j : I) := (column_counts_of_degrees hp W hb hx s hs hd j).1
  have va : 0<V := prod_pos fun i _=>(div_pos p0 (by norm_num)).trans_le (ca i)
  have vd : 0<Z := prod_pos fun i _=>(div_pos p0 (by norm_num)).trans_le (cd i)
  have dev (j : I) : |u j-1|≤4000*r := (column_counts_of_degrees hp W hb hx s hs hd j).2
  let U := ∏j,u j
  have up : U≤1001/1000 := by linarith only [(abs_le.mp (product_dev u (show 0≤4000*r by positivity) (by linarith only [r1]) dev univ)).2,r1]
  have un : 0≤U := prod_nonneg fun i _=>by unfold u ratio;positivity
  have f0 : 0≤67650/(p:ℝ) := by positivity
  have f1 : 67650/(p:ℝ)≤1/1000 := (div_le_iff₀ p0).mpr (by linarith only [show (10:ℝ)^60≤p by exact_mod_cast hp])
  have bound := strict_prod va vd f0 f1 un up (fraction_bounds (A b) ca) (fraction_bounds (D b x s) cd)
  have ueq : U=(2:ℝ)^(Coll.pairSet s).card*Z/V := by
    unfold U u ratio Z V volume
    rw [prod_div_distrib,prod_mul_distrib,Finset.prod_pow_eq_pow_sum,he]
  have a0 : 0<((Coll.strictSet (A b)).card:ℝ) := (mul_pos (by linarith : 0<1-67650/(p:ℝ)) va).trans_le (fraction_bounds (A b) ca).1
  have eq : kone μ (Coll.rawKer s) x=U*((Coll.strictSet (D b x s)).card/Z)/((Coll.strictSet (A b)).card/V) := by
    have count := PinnedSites.row_count (M b) (pins b) (pin_mem b) s hs μ (fun _=>rfl) x hx
    rw [strict,strict] at count
    rw [count,ueq]
    exact cancel_boxes va.ne' vd.ne' a0.ne'
  rw [←eq] at bound
  apply bound.trans
  rw [←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ p0.le
  norm_num

theorem point_of_degrees (hp : cutoff≤p) (W : WeilBound (ZMod p)) {b x : Flat p} (hb : Function.Injective b)
    (hx : x∈S b) (s : Sign) (hs : ∀i j,s i j=0 ∨ s i j=1 ∨ s i j= -1) (hd : ∀j,(pinNY s j).card≤6)
    (he : (Coll.pairSet s).card=∑j,(pinNY s j).card) :
    |kone (law hp W hb) (Coll.rawKer s) x-1|≤100000*(√(p:ℝ))⁻¹ := by
  let u := ratio b x s
  let r := (√(p:ℝ))⁻¹
  have r0 : 0≤r := by positivity
  have r1 : r≤1/10^30 := rate hp
  have f : (p:ℝ)⁻¹=r^2 := by rw [inv_pow,Real.sq_sqrt (Nat.cast_nonneg p)]
  have h := hard_of_degrees hp W hb hx s hs hd he
  rw [div_eq_mul_inv,f] at h
  have d := product_dev u (show 0≤4000*r by positivity) (by linarith only [r1]) (fun j=>(column_counts_of_degrees hp W hb hx s hs hd j).2) univ
  have a := abs_sub_le (kone (law hp W hb) (Coll.rawKer s) x) (∏j,u j) 1
  nlinarith only [a,h,d,mul_le_mul_of_nonneg_right r1 r0,r0]

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer
