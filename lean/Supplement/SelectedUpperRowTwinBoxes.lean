module

public import Supplement.SelectedUpperRowTwinPins

/-! Uniform six-site counts after fixing an outer row. The old cell has
at most two pins and each new cell has at most six. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.Twin
open Finset Sarkozy.Labellings Sarkozy.ExtractionK Sarkozy.JointRows Sarkozy.FiveType Sarkozy.Peyre
open LayerFold (Flat)
open LayerFold.Exterior (Sign Pins fixed augmented)
open LayerFold.Marginal (volume strict_fraction)
variable {p : ℕ} [Fact p.Prime]

abbrev D (b x : Flat p) (s : Sign) := pinAllowed (fixed (M b) x) (augmented (M b) (pins b) x s)
noncomputable def ratio (b x : Flat p) (s : Sign) (j : Fin 6) : ℝ :=
    2^(pinNY s j).card*((D b x s j).card:ℝ)/(A b j).card

theorem new_counts_of_degrees (hp : 10^14≤p) (W : WeilBound (ZMod p)) {b x : Flat p} (hb : Function.Injective b)
    (hx : x∈S b) (s : Sign) (hs : ∀i j,s i j=0 ∨ s i j=1 ∨ s i j= -1) (hd : ∀j,(pinNY s j).card≤4) (j : Fin 6) :
    let d := pinCount (pins b) j
    let k := (pinNY s j).card
    |(2:ℝ)^(d+k)*((D b x s j).card:ℝ)-p|≤99*√(p:ℝ) := by
  intro d k
  have big : (10:ℝ)^7≤√(p:ℝ) := (Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)).mpr
    (by exact_mod_cast (by norm_num : (10^7)^2=10^14).trans_le hp)
  have H := LayerFold.Middle.graded W (fixed (M b) x) (augmented (M b) (pins b) x s)
    (LayerFold.Exterior.augmented_signs hx (pin_signs hb) s hs) (LayerFold.Exterior.augmented_mem s) j
  rw [LayerFold.Exterior.count hx (pin_mem b)] at H
  have dmax : d+k≤6 := Nat.add_le_add (pin_degree hb j) (hd j)
  have major (m : ℕ) (h : m≤6) : gradedA m≤98 ∧ gradedB m≤31 ∧ (2:ℝ)^m≤64 := by
    interval_cases m <;> norm_num [gradedA,gradedB]
  have a := major (d+k) dmax
  have z : ((fixed (M b) x).card:ℝ)≤12 := by exact_mod_cast LayerFold.Exterior.fixed_card (cap b) x
  have price := mul_le_mul a.2.2 z (Nat.cast_nonneg _) (by norm_num)
  change |(2:ℝ)^(d+k)*((D b x s j).card:ℝ)-p|≤_ at H
  linarith only [H,a.2.1,price,big,mul_le_mul_of_nonneg_right a.1 (Real.sqrt_nonneg (p:ℝ))]

theorem new_counts (hp : 10^14≤p) (W : WeilBound (ZMod p)) {b x : Flat p} (hb : Function.Injective b)
    (hx : x∈S b) (fold : Bool) (j : Fin 6) :
    let s := matrix fold
    let d := pinCount (pins b) j
    let k := (pinNY s j).card
    |(2:ℝ)^(d+k)*((D b x s j).card:ℝ)-p|≤99*√(p:ℝ) :=
  new_counts_of_degrees hp W hb hx (matrix fold) (signs fold) (degrees fold) j

theorem column_counts_of_degrees (hp : 10^14≤p) (W : WeilBound (ZMod p)) {b x : Flat p} (hb : Function.Injective b)
    (hx : x∈S b) (s : Sign) (hs : ∀i j,s i j=0 ∨ s i j=1 ∨ s i j= -1) (hd : ∀j,(pinNY s j).card≤4) (j : Fin 6) :
    (p:ℝ)/65≤(D b x s j).card ∧ |ratio b x s j-1|≤120*(√(p:ℝ))⁻¹ := by
  let d := pinCount (pins b) j
  let k := (pinNY s j).card
  let a := ((A b j).card:ℝ)
  let v := ((D b x s j).card:ℝ)
  let R := √(p:ℝ)
  have big : (10:ℝ)^7≤R := (Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)).mpr
    (by exact_mod_cast (by norm_num : (10^7)^2=10^14).trans_le hp)
  have R0 : 0<R := by linarith only [big]
  have sq : R*R=(p:ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have rv := mul_le_mul_of_nonneg_right big R0.le
  have old := abs_le.mp (old_counts W hb j)
  have new := abs_le.mp (new_counts_of_degrees hp W hb hx s hs hd j)
  change -25≤2^d*a-(p:ℝ) ∧ 2^d*a-(p:ℝ)≤25 at old
  change -(99*R)≤2^(d+k)*v-(p:ℝ) ∧ 2^(d+k)*v-(p:ℝ)≤99*R at new
  have dmax : d+k≤6 := Nat.add_le_add (pin_degree hb j) (hd j)
  have low := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) dmax) (show 0≤v by positivity)
  have a0 : 0<a := by unfold a;exact_mod_cast (positive hp W hb j).card_pos
  have scale : 0<(2:ℝ)^d := by positivity
  constructor
  · change (p:ℝ)/65≤v
    linarith only [low,new.1,rv,sq]
  change |2^k*v/a-1|≤120*R⁻¹
  rw [div_sub_one a0.ne',abs_div,abs_of_pos a0,div_le_iff₀ a0,←div_eq_mul_inv,div_mul_eq_mul_div,le_div_iff₀ R0]
  apply (le_of_mul_le_mul_left (a:=2^d) _ scale)
  have both : (2:ℝ)^d*|2^k*v-a|≤99*R+25 := by
    rw [←abs_of_pos scale,←abs_mul,show (2:ℝ)^d*(2^k*v-a)=(2^(d+k)*v-p)-(2^d*a-p) by rw [pow_add];ring]
    apply (abs_sub ..).trans
    exact add_le_add (abs_le.mpr new) (abs_le.mpr old)
  nlinarith only [mul_le_mul_of_nonneg_right both R0.le,old.1,sq,rv,big]

theorem column_counts (hp : 10^14≤p) (W : WeilBound (ZMod p)) {b x : Flat p} (hb : Function.Injective b)
    (hx : x∈S b) (fold : Bool) (j : Fin 6) :
    (p:ℝ)/65≤(D b x (matrix fold) j).card ∧ |ratio b x (matrix fold) j-1|≤120*(√(p:ℝ))⁻¹ :=
  column_counts_of_degrees hp W hb hx (matrix fold) (signs fold) (degrees fold) j

theorem strict (B : Finset (ZMod p)) (pin : Pins p) : pinLab B pin=Coll.strictSet (pinAllowed B pin) := by
  ext y
  rw [mem_pinLab]
  simp only [Coll.strictSet,mem_filter,mem_univ,true_and]
  rfl

theorem fraction_bounds (A : Fin 6→Finset (ZMod p)) (hA : ∀ j,(p:ℝ)/65≤(A j).card) :
    (1-975/(p:ℝ))*volume A ≤ (Coll.strictSet A).card ∧
    ((Coll.strictSet A).card:ℝ) ≤ volume A := by
  have p0 : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  have pos (i : Fin 6) : 0<((A i).card:ℝ) := (div_pos p0 (by norm_num)).trans_le (hA i)
  let w := fun i=>Coll.unifOn (A i) (card_pos.mp (by exact_mod_cast pos i))
  let lam := FiniteLaw.pi w
  have h := Cuts.prob_injective_ge w (κ:=65) (fun i t=>by
    change (if t∈A i then ((A i).card:ℝ)⁻¹ else 0)≤_
    rw [ZMod.card]
    split <;> first | positivity | (rw [←one_div,div_le_div_iff₀ (pos i) p0];linarith only [hA i]))
  have eq := strict_fraction A (fun i=>card_pos.mp (by exact_mod_cast pos i))
  change prob lam Function.Injective*volume A=_ at eq
  have n : (Fintype.card (Fin 6)).choose 2=15 := by decide
  rw [n,ZMod.card] at h
  change _ ≤ prob lam Function.Injective at h
  have v0 : 0≤volume A := prod_nonneg fun _ _=>Nat.cast_nonneg _
  rw [←eq]
  refine ⟨mul_le_mul_of_nonneg_right (by convert h using 1; ring) v0,?_⟩
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (Cuts.prob_le_one' lam Function.Injective) v0

theorem strict_pos (hp : 10^14≤p) (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b) :
    (S b).Nonempty := by
  have p0 : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h := (fraction_bounds (A b) (fun j=>by linarith only [size hp W hb j,Nat.cast_nonneg (α:=ℝ) (A b j).card])).1
  have v : 0<volume (A b) := prod_pos fun i _=>by exact_mod_cast (positive hp W hb i).card_pos
  have k : 975/(p:ℝ)<1 := (div_lt_iff₀ p0).mpr (by linarith only [show (10:ℝ)^14≤p by exact_mod_cast hp])
  apply card_pos.mp
  rw [show S b=Coll.strictSet (A b) from strict ..]
  exact_mod_cast (mul_pos (sub_pos.mpr k) v).trans_le h

noncomputable abbrev law (hp : 10^14≤p) (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b) :=
  Coll.unifOn (S b) (strict_pos hp W hb)

end Sarkozy.RecordInduction.UpperPrime.JointRows.Twin
