module

public import Supplement.SelectedUpperRowTwinColumns
public import Supplement.SelectedUpperRowLayerMiddleNonlinear

/-! The exact signed kernel mass is the ratio of two injective box counts. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.Twin
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.UpperRecords
  Sarkozy.JointRows Sarkozy.JointRows.StarOps Sarkozy.JointRows.PaleyGauss Sarkozy.Labellings Sarkozy.ExtractionK
open LayerFold (Flat)
open LayerFold.Exterior (Sign Pins fixed augmented)
open LayerFold.Marginal (Sites column principal complement active change_measure orthogonal_sum volume strict_fraction)
variable {p : ℕ} [Fact p.Prime]

private theorem product_dev (u : Fin 6→ℝ) {z : ℝ} (z0 : 0≤z) (z1 : z≤1/1000)
    (h : ∀i,|u i-1|≤z) (L : Finset (Fin 6)) : |∏i∈L,u i - 1|≤12*z := by
  have H := Star.abs_prod_one_add_sub_one_le L (fun i=>u i-1) (β:=z) (fun i _=>h i)
  simp only [add_sub_cancel] at H
  have d := pow_le_pow_right₀ (by linarith : 1≤1+z) (show L.card≤6 from (card_le_univ _).trans_eq (by decide))
  have t := one_add_pow_le z0 6 (by push_cast;linarith only [z1])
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

theorem hard_of_degrees (hp : 10^14≤p) (W : WeilBound (ZMod p)) {b x : Flat p} (hb : Function.Injective b)
    (hx : x∈S b) (s : Sign) (hs : ∀i j,s i j=0 ∨ s i j=1 ∨ s i j= -1) (hd : ∀j,(pinNY s j).card≤4)
    (he : (Coll.pairSet s).card=∑j,(pinNY s j).card) :
    |kone (law hp W hb) (Coll.rawKer s) x-∏j,ratio b x s j|≤1000/(p:ℝ) := by
  let μ := law hp W hb
  let u := ratio b x s
  let V := volume (A b)
  let Z := volume (D b x s)
  let r := (√(p:ℝ))⁻¹
  have r0 : 0≤r := by positivity
  have r1 : r≤1/10000000 := RowFoldE.inv_sqrt_le hp
  have p0 : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  have ca (j : Fin 6) : (p:ℝ)/65≤(A b j).card := by linarith only [size hp W hb j,Nat.cast_nonneg (α:=ℝ) (A b j).card]
  have cd (j : Fin 6) := (column_counts_of_degrees hp W hb hx s hs hd j).1
  have va : 0<V := prod_pos fun i _=>(div_pos p0 (by norm_num)).trans_le (ca i)
  have vd : 0<Z := prod_pos fun i _=>(div_pos p0 (by norm_num)).trans_le (cd i)
  have dev (j : Fin 6) : |u j-1|≤120*r := (column_counts_of_degrees hp W hb hx s hs hd j).2
  let U := ∏j,u j
  have up : U≤1001/1000 := by linarith only [(abs_le.mp (product_dev u (show 0≤120*r by positivity) (by linarith only [r1]) dev univ)).2,r1]
  have un : 0≤U := prod_nonneg fun i _=>by unfold u ratio;positivity
  have f0 : 0≤975/(p:ℝ) := by positivity
  have f1 : 975/(p:ℝ)≤1/1000 := (div_le_iff₀ p0).mpr (by linarith only [show (10:ℝ)^14≤p by exact_mod_cast hp])
  have bound := strict_prod va vd f0 f1 un up (fraction_bounds (A b) ca) (fraction_bounds (D b x s) cd)
  have ueq : U=(2:ℝ)^(Coll.pairSet s).card*Z/V := by
    unfold U u ratio Z V volume
    rw [prod_div_distrib,prod_mul_distrib,Finset.prod_pow_eq_pow_sum,he]
  have a0 : 0<((Coll.strictSet (A b)).card:ℝ) := (mul_pos (by linarith : 0<1-975/(p:ℝ)) va).trans_le (fraction_bounds (A b) ca).1
  have eq : kone μ (Coll.rawKer s) x=U*((Coll.strictSet (D b x s)).card/Z)/((Coll.strictSet (A b)).card/V) := by
    have count := LayerFold.row_count (M b) (pins b) (pin_mem b) s hs μ (fun _=>rfl) x hx
    rw [strict,strict] at count
    rw [count,ueq]
    exact cancel_boxes va.ne' vd.ne' a0.ne'
  rw [←eq] at bound
  apply bound.trans
  rw [←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ p0.le
  norm_num

theorem hard (hp : 10^14≤p) (W : WeilBound (ZMod p)) {b x : Flat p} (hb : Function.Injective b)
    (hx : x∈S b) (fold : Bool) :
    |kone (law hp W hb) (Coll.rawKer (matrix fold)) x-∏j,ratio b x (matrix fold) j|≤1000/(p:ℝ) :=
  hard_of_degrees hp W hb hx (matrix fold) (signs fold) (degrees fold) (edges fold)

theorem point_of_degrees (hp : 10^14≤p) (W : WeilBound (ZMod p)) {b x : Flat p} (hb : Function.Injective b)
    (hx : x∈S b) (s : Sign) (hs : ∀i j,s i j=0 ∨ s i j=1 ∨ s i j= -1) (hd : ∀j,(pinNY s j).card≤4)
    (he : (Coll.pairSet s).card=∑j,(pinNY s j).card) :
    |kone (law hp W hb) (Coll.rawKer s) x-1|≤1500*(√(p:ℝ))⁻¹ := by
  let u := ratio b x s
  let r := (√(p:ℝ))⁻¹
  have r0 : 0≤r := by positivity
  have r1 : r≤1/10000000 := RowFoldE.inv_sqrt_le hp
  have f : (p:ℝ)⁻¹=r^2 := by rw [inv_pow,Real.sq_sqrt (Nat.cast_nonneg p)]
  have h := hard_of_degrees hp W hb hx s hs hd he
  rw [div_eq_mul_inv,f] at h
  have d := product_dev u (show 0≤120*r by positivity) (by linarith only [r1]) (fun j=>(column_counts_of_degrees hp W hb hx s hs hd j).2) univ
  have a := abs_sub_le (kone (law hp W hb) (Coll.rawKer s) x) (∏j,u j) 1
  nlinarith only [a,h,d,mul_le_mul_of_nonneg_right r1 r0,r0]

theorem point (hp : 10^14≤p) (W : WeilBound (ZMod p)) {b x : Flat p} (hb : Function.Injective b)
    (hx : x∈S b) (fold : Bool) :
    |kone (law hp W hb) (Coll.rawKer (matrix fold)) x-1|≤1500*(√(p:ℝ))⁻¹ :=
  point_of_degrees hp W hb hx (matrix fold) (signs fold) (degrees fold) (edges fold)

theorem remainder (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) {b x : Flat p}
    (hb : Function.Injective b) (hx : x∈S b) (fold : Bool) :
    let s := matrix fold
    |kone (law hp W hb) (Coll.rawKer s) x-1-∑j,(column (sites hp W hb) s x j-1)|≤(√(p:ℝ))⁻¹ := by
  intro s
  let u := ratio b x s
  let U := ∏j,u j
  let ν := sites hp W hb
  let r := (√(p:ℝ))⁻¹
  have r0 : 0≤r := by positivity
  have r1 : r≤1/10000000 := RowFoldE.inv_sqrt_le hp
  have f : (p:ℝ)⁻¹=r^2 := by rw [inv_pow,Real.sq_sqrt (Nat.cast_nonneg p)]
  have d := hard hp W hb hx fold
  have lin := LayerFold.Middle.product_error u (show 0≤120*r by positivity) (fun j=>(column_counts hp W hb hx fold j).2) univ
  rw [card_univ,Fintype.card_fin] at lin
  let z := 120*r
  have small : z≤1 := by linarith only [r1]
  have z0 : 0≤z := by positivity
  have major : 15+20*z+15*z^2+6*z^3+z^4≤57 := by
    linarith only [small,pow_le_one₀ z0 small (n:=2),pow_le_one₀ z0 small (n:=3),pow_le_one₀ z0 small (n:=4)]
  have err : |U-1-∑j,(u j-1)|≤57*z^2 := by
    change |U-1-∑j,(u j-1)|≤(1+z)^6-1-6*z at lin
    nlinarith only [lin,mul_le_mul_of_nonneg_right major (sq_nonneg z)]
  have soft : |∑j,(u j-1)-∑j,(column ν s x j-1)|≤6*(480/(p:ℝ)) := by
    rw [←sum_sub_distrib]
    apply (abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑_j : Fin 6,480/(p:ℝ) := sum_le_sum fun j _=>by
        rw [sub_sub_sub_cancel_right,abs_sub_comm]
        exact column_error hp h3 W hb hx fold j
      _ = _ := by simp [nsmul_eq_mul]
  let R := kone (law hp W hb) (Coll.rawKer s) x
  have eq : R-1-∑j,(column ν s x j-1)=(R-U)+(U-1-∑j,(u j-1))+(∑j,(u j-1)-∑j,(column ν s x j-1)) := by ring
  change |R-1-∑j,(column ν s x j-1)|≤r
  rw [eq]
  apply ((abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)).trans
  rw [div_eq_mul_inv,f] at d soft
  change |R-U|≤_ at d
  change _≤57*(120*r)^2 at err
  nlinarith only [d,err,soft,mul_le_mul_of_nonneg_right r1 r0,r0]

end Sarkozy.RecordInduction.UpperPrime.JointRows.Twin
