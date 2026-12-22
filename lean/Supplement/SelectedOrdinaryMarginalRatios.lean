module

public import Supplement.SelectedOrdinaryMarginalColumns

public import Supplement.SelectedOrdinaryMarginalPrime

/-! The four-pin normalizer is common to the two graphs in every column. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Marginal
open Finset Sarkozy.Labellings Sarkozy.ExtractionK Sarkozy.JointRows Sarkozy.SecondOrder
variable {p : ℕ} [Fact p.Prime]

noncomputable def normalizer (b : Flat p) (j : I) : ℝ := (p:ℝ)/(16*(A b j).card)
noncomputable def hardColumn (b x : Flat p) (d : Bool) (j : I) : ℝ :=
  2^(N d j).card*((D b x (matrix d) j).card:ℝ)/(p:ℝ)

theorem degree_cap (d : Bool) (j : I) : (pinNY (matrix d) j).card≤6 := by rw [degrees];cases d <;> decide

theorem normalizer_dev (hp : 10^14≤p) (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b) (j : I) :
    |normalizer b j-1|≤30*(√(p:ℝ))⁻¹ := by
  let R := √(p:ℝ)
  let a := (A b j).card
  have big : (10:ℝ)^7≤R := Base.sqrt_floor hp
  have R0 : 0<R := by linarith only [big]
  have sq : R*R=(p:ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have a0 : 0<(a:ℝ) := Nat.cast_pos.mpr (Base.positive hp W hb j).card_pos
  have den : (p:ℝ)≤32*(a:ℝ) := by
    have H:=Base.size hp W hb j
    change (p:ℝ)≤((4*(1001/1000))^2)*(a:ℝ) at H
    linarith only [H,a0]
  have err := old_counts W hb j
  rw [abs_sub_comm] at err
  change |(p:ℝ)-16*(a:ℝ)|≤10*R+199 at err
  change |(p:ℝ)/(16*(a:ℝ))-1|≤30*R⁻¹
  have d0 : 0<16*(a:ℝ) := by positivity
  rw [div_sub_one d0.ne',abs_div,abs_of_pos d0,div_le_iff₀ d0,←div_eq_mul_inv,div_mul_eq_mul_div,le_div_iff₀ R0]
  nlinarith only [mul_le_mul_of_nonneg_right err R0.le,den,sq,mul_le_mul_of_nonneg_right big R0.le]

theorem hard_dev (hp : 10^14≤p) (W : WeilBound (ZMod p)) {b x : Flat p} (hb : Function.Injective b)
    (good : x∈S b) (d : Bool) (j : I) : |hardColumn b x d j-1|≤3600*(√(p:ℝ))⁻¹ := by
  let R := √(p:ℝ)
  have pp : (0:ℝ)<p := Nat.cast_pos.mpr (Fact.out:p.Prime).pos
  have rp : 0<R := Real.sqrt_pos.mpr pp
  have sq : R*R=(p:ℝ) := Real.mul_self_sqrt pp.le
  have h := Base.new_counts_of_degrees hp W hb good (matrix d) (signs d) (degree_cap d) j
  change |(2:ℝ)^((pinCount (pins b) j)+(pinNY (matrix d) j).card)*((D b x (matrix d) j).card:ℝ)-p|≤3600*R at h
  rw [pin_degree hb,←degree_N] at h
  unfold hardColumn
  rw [div_sub_one pp.ne',abs_div,abs_of_pos pp,div_le_iff₀ pp,←div_eq_mul_inv,div_mul_eq_mul_div,le_div_iff₀ rp]
  nlinarith only [mul_le_mul_of_nonneg_right h rp.le,sq]

theorem ratio_eq {b x : Flat p} (d : Bool) (j : I) : ratio b x (matrix d) j=normalizer b j*hardColumn b x d j := by
  have pp : (p:ℝ)≠0 := (Nat.cast_pos.mpr (Fact.out:p.Prime).pos).ne'
  unfold ratio normalizer hardColumn
  rw [degree_N,pow_add]
  field_simp
  ring

theorem ratio_soft (hp : 10^14≤p) (W : WeilBound (ZMod p)) {b x : Flat p} (hb : Function.Injective b)
    (good : x∈S b) (d : Bool) (j : I) :
    |ratio b x (matrix d) j-soft b x d j-(normalizer b j-1)|≤200000/(p:ℝ) := by
  let n := normalizer b j
  let h := hardColumn b x d j
  let s := soft b x d j
  let r := (√(p:ℝ))⁻¹
  have r0 : 0≤r := by positivity
  have rr : r^2=(p:ℝ)⁻¹ := by rw [inv_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  have pp : 0≤(p:ℝ)⁻¹ := by positivity
  have n1 : |n-1|≤30*r := normalizer_dev hp W hb j
  have h1 : |h-1|≤3600*r := hard_dev hp W hb good d j
  have s1 : |h-s|≤24576/(p:ℝ) := (abs_sub_comm ..).trans_le (soft_count hb good d j)
  rw [ratio_eq]
  change |n*h-s-(n-1)|≤_
  rw [show n*h-s-(n-1)=(n-1)*(h-1)+(h-s) by ring]
  apply (abs_add_le ..).trans
  rw [abs_mul]
  have c := mul_le_mul n1 h1 (abs_nonneg _) (by positivity)
  rw [div_eq_mul_inv] at s1 ⊢
  nlinarith only [c,s1,rr,pp]

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Marginal
