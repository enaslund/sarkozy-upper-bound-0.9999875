module

public import Supplement.SelectedUpperRowLayerMarginalBoxes
public import Supplement.SelectedUpperRowLayerMarginalColumns

/-! Linearizing the six exact exterior counts costs at most 1/√p per
graph. All collisions inside an outer row are included in this estimate. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Marginal
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.UpperRecords
  Sarkozy.JointRows Sarkozy.JointRows.StarOps Sarkozy.JointRows.PaleyGauss Sarkozy.Labellings
  Sarkozy.ExtractionK
open LayerCycles (Y M)
open Exterior (Sign Pins fixed augmented unit error)
variable {p : ℕ} [Fact p.Prime]

private theorem product_dev (u : Fin 6→ℝ) {z : ℝ} (z0 : 0≤z) (z1 : z≤1/1000)
    (h : ∀i,|u i-1|≤z) (L : Finset (Fin 6)) : |∏i∈L,u i - 1|≤12*z := by
  have H := Star.abs_prod_one_add_sub_one_le L (fun i=>u i-1) (β:=z) (fun i _=>h i)
  simp only [add_sub_cancel] at H
  have d := pow_le_pow_right₀ (by linarith : 1≤1+z) (show L.card≤6 from (card_le_univ _).trans_eq (by decide))
  have t := one_add_pow_le z0 6 (by push_cast;linarith only [z1])
  push_cast at t
  linarith only [H,d,t]

private theorem linearise (u : Fin 6→ℝ) {z : ℝ} (z0 : 0≤z) (z1 : z≤1/1000)
    (h : ∀i,|u i-1|≤z) (L : Finset (Fin 6)) :
    |(∏i∈L,u i)-1-∑i∈L,(u i-1)| ≤ (L.card:ℝ)*(12*z^2) := by
  induction L using Finset.induction_on with
  | empty => simp
  | @insert j L hj ih =>
    rw [prod_insert hj,sum_insert hj,card_insert_of_notMem hj,Nat.cast_add_one]
    let P := ∏ i∈L,u i
    let T := ∑ i∈L,(u i-1)
    have eq : u j*P-1-((u j-1)+T)=(P-1-T)+(u j-1)*(P-1) := by ring
    change |u j*P-1-((u j-1)+T)|≤_
    rw [eq]
    apply (abs_add_le ..).trans
    rw [abs_mul]
    have a := mul_le_mul (h j) (product_dev u z0 z1 h L) (abs_nonneg _) z0
    change |P-1-T|≤_ at ih
    change _ * |P-1|≤_ at a
    linarith only [ih,a]

private theorem ratio_dev (hp : 10^14≤p) {k : ℕ} (hk : k≤3) {A D : ℝ}
    (a : unit p 2*(1-error p)≤A ∧ A≤unit p 2*(1+error p))
    (d : unit p (2+k)*(1-error p)≤D ∧ D≤unit p (2+k)*(1+error p)) :
    |2^k*D/A-1|≤200*(√(p:ℝ))⁻¹ := by
  let r := (√(p:ℝ))⁻¹
  let U := unit p 2
  have r0 : 0≤r := by positivity
  have r1 : r≤1/10000000 := RowFoldE.inv_sqrt_le hp
  have p0 : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  have u0 : 0<U := by unfold U unit;positivity
  have eq : (2:ℝ)^k*unit p (2+k)=U := by interval_cases k <;> norm_num [U,unit] <;> ring
  have dl := mul_le_mul_of_nonneg_left d.1 (show 0≤(2:ℝ)^k by positivity)
  have dh := mul_le_mul_of_nonneg_left d.2 (show 0≤(2:ℝ)^k by positivity)
  rw [←mul_assoc,eq] at dl dh
  change U*(1-81*r)≤A ∧ A≤U*(1+81*r) at a
  change U*(1-81*r)≤_ at dl
  change _≤U*(1+81*r) at dh
  have A0 : 0<A := (mul_pos u0 (by linarith only [r1])).trans_le a.1
  have t : 162*r≤200*r*(1-81*r) := by nlinarith only [mul_le_mul_of_nonneg_right r1 r0]
  have price := mul_le_mul_of_nonneg_left t u0.le
  have pay := mul_le_mul_of_nonneg_left a.1 (show 0≤200*r by positivity)
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ A0]
    linarith only [price,pay,dl,a.2]
  · rw [sub_le_iff_le_add,div_le_iff₀ A0]
    linarith only [price,pay,dh,a.1]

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

set_option maxHeartbeats 600000 in
theorem hard_row (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b : Y p)
    (hb : Function.Injective (unc b)) (x : Flat p) (hx : x∈S b) (s : Sign)
    (hs : ∀ i j,s i j=0 ∨ s i j=1 ∨ s i j= -1) {k : ℕ} (hk : k≤3)
    (edges : (Coll.pairSet s).card=6*k) (degree : ∀j,(pinNY s j).card=k) :
    (∀j,|ratio b x s j-1|≤200*(√(p:ℝ))⁻¹) ∧
      |kone (flatRef hp h3 W b hb) (Coll.rawKer s) x-∏i,ratio b x s i|≤500/(p:ℝ) := by
  let μ := flatRef hp h3 W b hb
  let A := pinAllowed (M b) (pins b)
  let D := pinAllowed (fixed (M b) x) (augmented (M b) (pins b) x s)
  let u := ratio b x s
  let r := (√(p:ℝ))⁻¹
  have r0 : 0≤r := by positivity
  have r1 : r≤1/10000000 := RowFoldE.inv_sqrt_le hp
  have p0 : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  have a := site_counts hp W (M b) ((middle_card b).trans (by decide)) (pins b) (pin_signs b)
    (pin_mem b) (two_pins b hb) (by decide)
  have d := site_counts hp W (fixed (M b) x) (Exterior.fixed_card (middle_card b) x) _ (Exterior.augmented_signs hx (pin_signs b) s hs)
    (Exterior.augmented_mem s) (fun j=>by rw [Exterior.count hx (pin_mem b),two_pins b hb,degree j]) (by omega : 2+k≤5)
  have ca (i : Fin 6) : (p:ℝ)/33≤(A i).card := (minimum hp (by decide : 2≤5)).trans (a i).1
  have cd (i : Fin 6) : (p:ℝ)/33≤(D i).card := (minimum hp (by omega : 2+k≤5)).trans (d i).1
  have va : 0<volume A := prod_pos fun i _=>(div_pos p0 (by norm_num)).trans_le (ca i)
  have vd : 0<volume D := prod_pos fun i _=>(div_pos p0 (by norm_num)).trans_le (cd i)
  have dev (j : Fin 6) : |u j-1|≤200*r := by
    unfold u ratio
    rw [degree]
    exact ratio_dev hp hk (a j) (d j)
  have z0 : 0≤200*r := by positivity
  have z1 : 200*r≤1/1000 := by linarith only [r1]
  let U := ∏j,u j
  have up : U≤1001/1000 := by linarith only [(abs_le.mp (product_dev u z0 z1 dev univ)).2,r1]
  have un : 0≤U := prod_nonneg fun i _=>by unfold u ratio;positivity
  have f0 : 0≤495/(p:ℝ) := by positivity
  have f1 : 495/(p:ℝ)≤1/1000 := (div_le_iff₀ p0).mpr (by linarith only [show (10:ℝ)^14≤p by exact_mod_cast hp])
  have bound := strict_prod va vd f0 f1 un up (fraction_bounds A ca) (fraction_bounds D cd)
  have ueq : U=(2:ℝ)^(6*k)*volume D/volume A := by
    unfold U u ratio volume
    simp_rw [degree]
    rw [prod_div_distrib,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,←pow_mul,Nat.mul_comm]
  have a0 : 0<((Coll.strictSet A).card:ℝ) := (mul_pos (by linarith : 0<1-495/(p:ℝ)) va).trans_le (fraction_bounds A ca).1
  have eq : kone μ (Coll.rawKer s) x=U*((Coll.strictSet D).card/volume D)/((Coll.strictSet A).card/volume A) := by
    have count := LayerFold.row_count (M b) (pins b) (pin_mem b) s hs μ (flat_weight hp h3 W b hb) x hx
    have strict (B : Finset (ZMod p)) (pin : Pins p) : pinLab B pin=Coll.strictSet (pinAllowed B pin) := by
      ext y
      rw [mem_pinLab]
      simp only [Coll.strictSet,mem_filter,mem_univ,true_and]
      rfl
    rw [strict,strict] at count
    rw [count,edges,ueq]
    exact cancel_boxes va.ne' vd.ne' a0.ne'
  rw [←eq] at bound
  exact ⟨dev,bound.trans (by rw [←mul_div_assoc];apply div_le_div_of_nonneg_right _ p0.le;norm_num)⟩

theorem column_remainder (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b : Y p)
    (hb : Function.Injective (unc b)) (x : Flat p) (hx : x∈S b) (s : Sign)
    (hs : ∀ i j,s i j=0 ∨ s i j=1 ∨ s i j= -1) {k : ℕ} (hk : k≤3)
    (edges : (Coll.pairSet s).card=6*k) (degree : ∀j,(pinNY s j).card=k) :
    let u := ratio b x s
    |kone (flatRef hp h3 W b hb) (Coll.rawKer s) x-1-∑j,(column (sites hp h3 W b hb) s x j-1)|≤
      1940/(p:ℝ)+|(∏j,u j)-1-∑j,(u j-1)| := by
  intro u
  let U := ∏j,u j
  let μ := flatRef hp h3 W b hb
  let ν := sites hp h3 W b hb
  have bound := (hard_row hp h3 W b hb x hx s hs hk edges degree).2
  change |kone μ _ x-U|≤_ at bound
  have soft : |∑j,(u j-1)-∑j,(column ν s x j-1)|≤6*(240/(p:ℝ)) := by
    rw [←sum_sub_distrib]
    apply (abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑_j : Fin 6, 240/(p:ℝ) := sum_le_sum fun j _=>by
        rw [sub_sub_sub_cancel_right,abs_sub_comm]
        exact column_error hp h3 W b hb x hx s hs j ((degree j).le.trans hk)
      _ = _ := by simp [nsmul_eq_mul]
  have decomp : kone μ (Coll.rawKer s) x-1-∑j,(column ν s x j-1)=
      (kone μ (Coll.rawKer s) x-U)+(U-1-∑j,(u j-1))+(∑j,(u j-1)-∑j,(column ν s x j-1)) := by ring
  change |kone μ _ x-1-∑j,(column ν s x j-1)|≤_
  rw [decomp]
  apply ((abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)).trans
  change _ ≤1940/(p:ℝ)+|U-1-∑j,(u j-1)|
  simp only [div_eq_mul_inv] at bound soft ⊢
  linarith only [bound,soft]

theorem remainder (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b : Y p)
    (hb : Function.Injective (unc b)) (x : Flat p) (hx : x∈S b) (s : Sign)
    (hs : ∀ i j,s i j=0 ∨ s i j=1 ∨ s i j= -1) {k : ℕ} (hk : k≤3)
    (edges : (Coll.pairSet s).card=6*k) (degree : ∀j,(pinNY s j).card=k) :
    |kone (flatRef hp h3 W b hb) (Coll.rawKer s) x - 1 -
      ∑j,(column (sites hp h3 W b hb) s x j-1)| ≤ (√(p:ℝ))⁻¹ := by
  let u := ratio b x s
  let r := (√(p:ℝ))⁻¹
  have r0 : 0≤r := by positivity
  have r1 : r≤1/10000000 := RowFoldE.inv_sqrt_le hp
  have f : (p:ℝ)⁻¹=r^2 := by rw [inv_pow,Real.sq_sqrt (Nat.cast_nonneg p)]
  have dev := (hard_row hp h3 W b hb x hx s hs hk edges degree).1
  have lin := linearise u (show 0≤200*r by positivity) (by linarith only [r1]) dev univ
  rw [card_univ,Fintype.card_fin] at lin
  apply (column_remainder hp h3 W b hb x hx s hs hk edges degree).trans
  change 1940/(p:ℝ)+|(∏j,u j)-1-∑j,(u j-1)|≤r
  rw [div_eq_mul_inv,f]
  change |(∏j,u j)-1-∑j,(u j-1)|≤(6:ℝ)*(12*(200*r)^2) at lin
  nlinarith only [lin,mul_le_mul_of_nonneg_right r1 r0,r0]

end Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Marginal
