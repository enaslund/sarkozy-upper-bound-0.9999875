module

public import Supplement.SelectedUpperRowTwinJointVerified
public import Supplement.SelectedUpperRowTwinMeans

/-! For the matching sign matrix the leading price is tight. With two or
fewer pins at each site the counting error in the old cell is at most 25. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.Twin.MatchTail
open Finset Sarkozy.ExtractionK Sarkozy.Labellings Sarkozy.JointRows Sarkozy.JointRows.StarOps Sarkozy.FiveType
open LayerFold (Flat)
variable {p : ℕ} [Fact p.Prime]

abbrev cutoff : ℕ := 10^22
noncomputable abbrev κ : ℝ := 40000000001/10^10
noncomputable abbrev β : ℝ := 21/10^12

omit [Fact p.Prime] in
theorem sqrt_floor (big : cutoff≤p) : (10^11:ℝ)≤√(p:ℝ) := by
  apply (Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)).mpr
  have h : (10:ℝ)^22≤p := by exact_mod_cast big
  linarith only [h]

omit [Fact p.Prime] in
theorem tail_rate (big : cutoff≤p) : (√(p:ℝ))⁻¹≤1/(10^11) := by
  rw [←one_div]
  exact one_div_le_one_div_of_le (by norm_num) (sqrt_floor big)

omit [Fact p.Prime] in
theorem small_floor (big : cutoff≤p) : 10^14≤p := (by norm_num [cutoff] : 10^14≤cutoff).trans big

theorem size (hp : 10^14≤p) (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b) (j : Fin 6) :
    (p:ℝ)≤κ*((A b j).card:ℝ) := by
  have h := (abs_le.mp (old_counts W hb j)).1
  have P : (10:ℝ)^14≤p := by exact_mod_cast hp
  have d := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (pin_degree hb j)
  have k := mul_le_mul_of_nonneg_right d (Nat.cast_nonneg (α:=ℝ) (A b j).card)
  dsimp only [κ]
  linarith only [k,h,P]

theorem density (hp : 10^14≤p) (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b)
    (j : Fin 6) (t : ZMod p) : (sites hp W hb j).weight t≤κ/(p:ℝ) := by
  have a : 0<((A b j).card:ℝ) := by exact_mod_cast (positive hp W hb j).card_pos
  have p0 : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  change (if t∈A b j then ((A b j).card:ℝ)⁻¹ else 0)≤_
  split
  · rw [←one_div,div_le_div_iff₀ a p0,one_mul];exact size hp W hb j
  · apply div_nonneg (by norm_num [κ]) p0.le

theorem means (hp : 10^14≤p) (big : cutoff≤p) (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b)
    (i j : Fin 6) (t : ZMod p) (nz : (sites hp W hb i).weight t≠0) : |mchi (sites hp W hb j) t|≤β := by
  have mem : t∈A b i := by by_contra n;exact nz (ite_eq_right n)
  have H := Twin.mean_scaled_numerator W hb j t (mem_filter.mp mem).2.1
  let R := √(p:ℝ)
  have Rbig : (10^11:ℝ)≤R := sqrt_floor big
  have sq : R*R=(p:ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have cost := mul_le_mul_of_nonneg_right Rbig (show 0≤R from Real.sqrt_nonneg _)
  have n := (abs_le.mp (old_counts W hb j)).1
  have cn : 0<((A b j).card:ℝ) := by exact_mod_cast (positive hp W hb j).card_pos
  apply (PinCoordinate.mchi_unifOn_le _ _ _).trans
  rw [div_le_iff₀ cn]
  simp only [Int.cast_sum] at H ⊢
  apply (le_of_mul_le_mul_left (a:=(2:ℝ)^(pinCount (pins b) j)) _ (by positivity))
  dsimp only [β]
  linarith only [H,n,sq,cost,Rbig]

end Sarkozy.RecordInduction.UpperPrime.JointRows.Twin.MatchTail
