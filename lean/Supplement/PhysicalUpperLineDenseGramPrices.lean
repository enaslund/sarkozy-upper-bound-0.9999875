module

public import Supplement.PhysicalUpperLineDenseHidden
public import Sarkozy.SpectralD.Features

/-! One bound for every off-diagonal Gram entry of the physical dense
star dictionary. Its supports have between two and five leaves. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge
open Finset Sarkozy.SpectralC Sarkozy.SpectralD Sarkozy.PartV
variable {p : ℕ}

noncomputable def pivotPrice (p : ℕ) := density (√((p:ℝ)⁻¹)) (p:ℝ)⁻¹
noncomputable def gramPrice (p : ℕ) :=
  let q := (p:ℝ)⁻¹
  Real.sqrt (((9*rp p+21*q)^2+q*(pivotPrice p-1))/(1-q)^2)

theorem frame_price (hp : P3≤p) :
    1+71*gramPrice p = frame (√((p:ℝ)⁻¹)) (p:ℝ)⁻¹ := by
  have big : (167*2^40:ℝ) ≤ p := by exact_mod_cast hp
  have q : (p:ℝ)⁻¹≤1 := inv_le_one_of_one_le₀ (by linarith)
  rw [gramPrice,frame,Real.sqrt_div' _ (sq_nonneg _),Real.sqrt_sq (by linarith : 0≤1-(p:ℝ)⁻¹),Real.sqrt_inv]
  unfold rp pivotPrice
  rw [Real.sqrt_inv];ring

theorem gramPrice_nonnegative (p : ℕ) : 0≤gramPrice p := Real.sqrt_nonneg _

private theorem params (hp : P3≤p) :
    0≤rp p ∧ rp p≤1 ∧ (p:ℝ)⁻¹≤rp p ∧ 0≤(p:ℝ)⁻¹*(pivotPrice p-1) := by
  have big : (167*2^40:ℝ)≤p := by exact_mod_cast hp
  have h : 1≤√(p:ℝ) := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
  have rp0 : 0≤rp p := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have rp1 : rp p≤1 := inv_le_one_of_one_le₀ h
  have q1 : (p:ℝ)⁻¹<1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hn := (le_div_iff₀ (by linarith : 0<1-(p:ℝ)⁻¹)).mp (unit_nonnegative hp)
  refine ⟨rp0,rp1,?_,by simpa [pivotPrice] using hn⟩
  rw [←rp_sq (p:=p)]
  nlinarith only [mul_nonneg rp0 (sub_nonneg.mpr rp1)]

private theorem base (hp : P3≤p) (n : ℕ) (hn : n≤10) :
    0≤aConst p n ∧ aConst p n≤9*rp p := by
  obtain ⟨r,_,q,_⟩ := params hp
  interval_cases n <;> constructor <;> norm_num [aConst] <;> first | positivity | linarith

private theorem price_le (p : ℕ) {x : ℝ} (h : x≤(9*rp p+21*(p:ℝ)⁻¹)^2+(p:ℝ)⁻¹*(pivotPrice p-1)) :
    √(x/(1-(p:ℝ)⁻¹)^2) ≤ gramPrice p :=
  Real.sqrt_le_sqrt (div_le_div_of_nonneg_right h (sq_nonneg _))

theorem singleton_price (hp : P3≤p) :
    √((p:ℝ)⁻¹*(1+(p:ℝ)⁻¹)/(1-(p:ℝ)⁻¹)^2) ≤ gramPrice p := by
  apply price_le
  obtain ⟨r,r1,q,d⟩ := params hp
  have q0 := inv_nonneg.mpr (Nat.cast_nonneg (α:=ℝ) p)
  have e := mul_le_mul_of_nonneg_left (show 1+(p:ℝ)⁻¹≤2 by linarith) q0
  nlinarith only [e,d,rp_sq (p:=p),mul_nonneg r q0,sq_nonneg (p:ℝ)⁻¹]

theorem pair_price (hp : P3≤p) {a b c m : ℕ} (ha : 2≤a) (hb : 2≤b)
    (ha5 : a≤5) (hb5 : b≤5) (hc : c≤5) (hm : m≤10) :
    √(((aConst p m+((c:ℝ)+((a:ℝ)-1)*((b:ℝ)-1))*(p:ℝ)⁻¹)^2+(p:ℝ)⁻¹*(pivotPrice p-1))/(1-(p:ℝ)⁻¹)^2)
      ≤ gramPrice p := by
  apply price_le
  refine add_le_add ?_ le_rfl
  obtain ⟨lo,hi⟩ := base hp m hm
  have ca : 1≤(a:ℝ) := by exact_mod_cast (show 1≤a by omega)
  have cb : 1≤(b:ℝ) := by exact_mod_cast (show 1≤b by omega)
  have A : (a:ℝ)≤5 := by exact_mod_cast ha5
  have B : (b:ℝ)≤5 := by exact_mod_cast hb5
  have C : (c:ℝ)≤5 := by exact_mod_cast hc
  have pp : ((a:ℝ)-1)*((b:ℝ)-1)≤4*4 := mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
  apply pow_le_pow_left₀ (add_nonneg lo (mul_nonneg (add_nonneg (by positivity) (mul_nonneg (by linarith) (by linarith))) (by positivity)))
  exact add_le_add hi (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

theorem mixed_out_price (hp : P3≤p) {m : ℕ} (hm : 2≤ m) (h5 : m≤5) :
    √((rp p^2*(1+((m:ℝ)-1)*rp p)^2+(m:ℝ)^2*(p:ℝ)⁻¹)/(1-(p:ℝ)⁻¹)^2) ≤ gramPrice p := by
  apply price_le
  obtain ⟨r,r1,_,d⟩ := params hp
  have M : (m:ℝ)≤5 := by exact_mod_cast h5
  have L : 1≤(m:ℝ) := by exact_mod_cast (show 1≤ m by omega)
  have q := inv_nonneg.mpr (Nat.cast_nonneg (α:=ℝ) p)
  have t := mul_le_mul (by linarith : (m:ℝ)-1≤4) r1 r (by norm_num)
  have e := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by nlinarith only [mul_nonneg (sub_nonneg.mpr L) r]) (by linarith : 1+((m:ℝ)-1)*rp p≤5) 2) (sq_nonneg (rp p))
  have f := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg m) M 2) q
  nlinarith only [e,f,d,rp_sq (p:=p),mul_nonneg r q,sq_nonneg (p:ℝ)⁻¹]

theorem mixed_in_price (hp : P3≤p) {m : ℕ} (hm : 2≤ m) (h5 : m≤5) :
    √(((p:ℝ)⁻¹*(((m:ℝ)-1)*rp p)^2+(aConst p (m-1)+(p:ℝ)⁻¹)^2)/(1-(p:ℝ)⁻¹)^2) ≤ gramPrice p := by
  apply price_le
  obtain ⟨r,r1,qr,d⟩ := params hp
  have q := inv_nonneg.mpr (Nat.cast_nonneg (α:=ℝ) p)
  have small : aConst p (m-1)≤3*rp p := by
    interval_cases m <;> norm_num [aConst] <;> linarith
  have M : (m:ℝ)≤5 := by exact_mod_cast h5
  have L : 1≤(m:ℝ) := by exact_mod_cast (show 1≤ m by omega)
  have t := mul_le_mul (by linarith : (m:ℝ)-1≤4) r1 r (by norm_num)
  have e := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr L) r) t 2) q
  have f := pow_le_pow_left₀ (add_nonneg (base hp _ (by omega : m-1≤10)).1 q)
    (by linarith : aConst p (m-1)+(p:ℝ)⁻¹≤4*rp p) 2
  nlinarith only [e,f,d,rp_sq (p:=p),mul_nonneg r q,sq_nonneg (p:ℝ)⁻¹]

end Sarkozy.RecordInduction.UpperRepair.DenseMerge
