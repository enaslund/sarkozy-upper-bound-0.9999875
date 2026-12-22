module

public import Supplement.PhysicalUpperSoftNineFrame

/-! Rational upper rounding for the physical Gram rows. A unit in the squared
integer radicand separates the rounded tenth from the unrounded bound. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Frame
open Finset Sarkozy.SpectralC Sarkozy.SpectralD
open scoped BigOperators symmDiff

def tenth (A B : ℕ) := Nat.sqrt (100*(A^2+B))+1

theorem tenth_gap (A B : ℕ) : (A:ℝ)^2+B+1/100 ≤ ((tenth A B:ℝ)/10)^2 := by
  have h : 100*(A^2+B)+1 ≤ (tenth A B)^2 := Nat.lt_succ_sqrt' _
  have hr : (100:ℝ)*((A:ℝ)^2+(B:ℝ))+1≤(tenth A B:ℝ)^2 := by exact_mod_cast h
  linarith

theorem tenth_small (A B : ℕ) (ha : A≤9) (hb : B≤81) : (tenth A B:ℝ)/10 ≤ 20 := by
  have bound : 100*(A^2+B) ≤ 100*(9^2+81) := Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.pow_le_pow_left ha 2) hb)
  have h := Nat.sqrt_le_sqrt bound
  rw [show Nat.sqrt (100*(9^2+81)) = 127 by decide +kernel] at h
  unfold tenth
  push_cast
  exact (div_le_iff₀ (by norm_num)).mpr (by exact_mod_cast (show Nat.sqrt (100*(A^2+B))+1≤20*10 by omega))

private theorem scaled_root {r q x t A B K : ℝ} (hr : 0≤r) (hq : q=r^2) (hq0 : q≤1/1000000)
    (hx : 0≤x) (hx' : x≤(A+1/10000)*r) (ht : t≤(B+1/10000)*q)
    (ha : A≤9) (hk : 0≤K) (hk' : K≤20) (gap : A^2+B+1/100≤K^2) :
    Real.sqrt ((x^2+t)/(1-q)^2)≤K*r := by
  have den : (999999/1000000:ℝ) ≤ 1-q := by linarith
  apply (Real.sqrt_le_iff).mpr
  refine ⟨mul_nonneg hk hr,(div_le_iff₀ (sq_pos_of_pos (by linarith))).mpr ?_⟩
  have hK := pow_le_pow_left₀ hk hk' 2
  have hnum : (A+1/10000)^2+(B+1/10000) ≤ K^2*(999999/1000000)^2 := by
    nlinarith only [ha,hK,gap]
  have hx2 := pow_le_pow_left₀ hx hx' 2
  have ht' := mul_le_mul_of_nonneg_right hnum (sq_nonneg r)
  have hden := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤999999/1000000) den 2) (sq_nonneg (K*r))
  rw [hq] at ht
  nlinarith only [hx2,ht,ht',hden]

theorem radius {p : ℕ} (hp : 2^47≤p) : 0≤rp p ∧ rp p≤1/8000000 :=
  ⟨inv_nonneg.mpr (Real.sqrt_nonneg _),(UpperPrime.FE.rate (show 2^46≤p by omega)).trans (by norm_num)⟩

private theorem q_small {p : ℕ} (hp : 2^47≤p) : (p:ℝ)⁻¹ ≤ 1/1000000 := by
  have h := pow_le_pow_left₀ (radius hp).1 (radius hp).2 2
  rw [rp_sq] at h
  linarith

theorem rounded_root {p : ℕ} (hp : 2^47≤p) (A B : ℕ) (ha : A≤9) (hb : B≤81)
    (x t : ℝ) (hx : 0≤x) (hx' : x≤((A:ℝ)+1/10000)*rp p) (ht : t≤((B:ℝ)+1/10000)*(p:ℝ)⁻¹) :
    Real.sqrt ((x^2+t)/(1-(p:ℝ)⁻¹)^2) ≤ (tenth A B:ℝ)/10*rp p :=
  scaled_root (radius hp).1 rp_sq.symm (q_small hp) hx hx' ht (by exact_mod_cast ha)
    (by positivity) (tenth_small A B ha hb) (tenth_gap A B)

theorem q_le_r (p : ℕ) (hp : 2^47≤p) : (p:ℝ)⁻¹ ≤ (1/8000000)*rp p := by
  rw [←rp_sq (p:=p),pow_two]
  exact mul_le_mul_of_nonneg_right (radius hp).2 (radius hp).1

def lead (m : ℕ) : ℕ := if m≤2 then 0 else m-1

theorem a_upper {p : ℕ} (m : ℕ) : aConst p m ≤ (lead m:ℝ)*rp p+(p:ℝ)⁻¹ := by
  have h0 : 0≤(p:ℝ)⁻¹ := by positivity
  by_cases h : m≤2
  · interval_cases m <;> simp [lead,aConst,h0]
  · have hm : 1 ≤ m := by omega
    simp [lead,aConst,h,show ¬m≤1 by omega,show m≠2 by omega,Nat.cast_sub hm,h0]

theorem single_tenth {p : ℕ} (hp : 2^47≤p) : single p ≤ 11/10*rp p := by
  have hr := radius hp
  have q := q_small hp
  unfold single
  rw [←rp_sq (p:=p)] at q ⊢
  apply Real.sqrt_le_iff.mpr ⟨mul_nonneg (by norm_num) hr.1,(div_le_iff₀ (sq_pos_of_pos (by linarith))).mpr ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (show 1+rp p^2 ≤ 1000001/1000000 by linarith) (sq_nonneg (rp p))
  have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤999999/1000000)
    (show (999999/1000000:ℝ)≤1-rp p^2 by linarith) 2) (sq_nonneg (11/10*rp p))
  nlinarith only [h1,h2,sq_nonneg (rp p)]

end Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Frame
