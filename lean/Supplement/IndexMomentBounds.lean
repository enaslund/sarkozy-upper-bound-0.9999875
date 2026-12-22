module

public import Supplement.LedgerInputs
public import Supplement.ChargeFixedExp
public import Sarkozy.MainTarget.IndexMoment

/-! The depth-64 index moment at the published exponent. The odd factors are
controlled by additive prices. The scale, the factor at two, and the cost of
finite-depth conditioning are included explicitly. -/

@[expose] public section

open Finset

namespace Sarkozy.RecordInduction.IndexMoment

open Sarkozy.PartVLaws Sarkozy.MainTarget
open ChargeIntervals.Fixed

private theorem exp_upper (q r : ℚ) (h : below (exp (pt q)) r = true) :
    Real.exp (q : ℝ) ≤ (r : ℝ) := of_below (fits_exp (fits_point q)) h

private theorem exp_lower (q r : ℚ) (h : above (exp (pt q)) r = true) :
    (r : ℝ) ≤ Real.exp (q : ℝ) := of_above (fits_exp (fits_point q)) h

theorem log_range {p : ℕ} (hp : 0 < p) (hq : p ≤ PartV.Q3) : Real.log p ≤ 16.9 := by
  apply (Real.log_le_iff_le_exp (by exact_mod_cast hp)).mpr
  have h := exp_lower 16.9 19951586 (by decide +kernel)
  have ht : (p : ℝ) ≤ 19951586 := by exact_mod_cast hq
  exact ht.trans (by norm_num at h ⊢; exact h)

theorem z_range {p : ℕ} (hp : 1 ≤ p) (hq : p ≤ PartV.Q3) :
    1 ≤ (p : ℝ) ^ (decay/18) ∧ (p : ℝ) ^ (decay/18) ≤ IndexCert.Zhat := by
  have hb : 0 ≤ decay/18 := by norm_num [decay]
  refine ⟨Real.one_le_rpow (by exact_mod_cast hp) hb, ?_⟩
  rw [Real.rpow_def_of_pos (by exact_mod_cast (show 0 < p by omega))]
  refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (log_range (by omega) hq) hb)).trans ?_
  have h := exp_upper (16.9 * (1814179/2000000000/18)) (1000857/10^6) (by decide +kernel)
  norm_num [decay, IndexCert.Zhat] at h ⊢
  exact h

private theorem scale_price : (blockScale : ℝ) ^ (decay/36) ≤ 1.000344474511 := by
  have hl := exp_lower 13.66893446 863660 (by decide +kernel)
  have hlog : Real.log (blockScale : ℝ) ≤ 13.66893446 :=
    (Real.log_le_iff_le_exp (by norm_num [blockScale])).mpr (by norm_num [blockScale] at hl ⊢; exact hl)
  rw [Real.rpow_def_of_pos (by norm_num [blockScale])]
  apply (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hlog (show 0 ≤ decay/36 by norm_num [decay]))).trans
  have h := exp_upper (13.66893446 * (1814179/2000000000/36)) 1.000344474511 (by decide +kernel)
  norm_num [decay] at h ⊢
  exact h

private theorem two_price : Ltwo 64 ((2 : ℝ) ^ (decay/18)) ≤ 1.000059633343 := by
  let z := (2 : ℝ) ^ (decay/18)
  have hp : 1 ≤ z := Real.one_le_rpow (by norm_num) (by norm_num [decay])
  have hz : z ≤ 1.000034930973 := by
    dsimp [z]
    rw [Real.rpow_def_of_pos (by norm_num)]
    have hl := exp_lower 0.693147180561 2 (by decide +kernel)
    have hlog : Real.log 2 ≤ 0.693147180561 :=
      (Real.log_le_iff_le_exp (by norm_num)).mpr (by norm_num at hl ⊢; exact hl)
    apply (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hlog (show 0 ≤ decay/18 by norm_num [decay]))).trans
    have h := exp_upper (0.693147180561 * (1814179/2000000000/18)) 1.000034930973 (by decide +kernel)
    norm_num [decay] at h ⊢
    exact h
  have h2 := rpow_neg_half_le (x := 2) (c := (0.707106782 : ℝ)) (by norm_num) (by norm_num)
  have hq : 0 ≤ (z/2)^63 := by positivity
  have hzall : z * (1-(z/2)^63) / (2-z) ≤ 1.000034930973 / (2-1.000034930973) :=
    (div_le_div_of_nonneg_right (by nlinarith [mul_nonneg (by linarith : 0 ≤ z) hq] : z*(1-(z/2)^63) ≤ z)
      (by linarith)).trans (div_le_div₀ (by norm_num) hz (by norm_num) (by linarith))
  have hz65 := pow_le_pow_left₀ (show 0 ≤ z by linarith) hz 65
  have hsum := (mul_le_mul_of_nonneg_left (add_le_add h2 hzall) (by linarith : 0 ≤ z-1)).trans
    (mul_le_mul_of_nonneg_right (by linarith : z-1 ≤ 1.000034930973-1) (by norm_num))
  change 1 + ((z-1)*(_ + z*(1-(z/2)^63)/(2-z)) + topErr 2 64*(z^65-1))/(1-topErr 2 64) ≤ _
  simp only [topErr, Nat.cast_ofNat]
  norm_num at hz65 hsum ⊢
  linarith

noncomputable def oddPrice (p : ℕ) : ℝ :=
  let z := (p : ℝ) ^ (decay/18)
  (z-1) * Real.sqrt p / (p-z)

/-- The physical index moment follows from the positive odd-prime sum. -/
theorem moment_of_odd_prices
    (h : ∑ p ∈ indexPrimes PartV.Q3, oddPrice p ≤ 0.225086593) :
    paperRIAt decay ≤ 1.25293730802 := by
  have hz0 : 0 ≤ decay := by norm_num [decay]
  have hz18 : decay < 18 := by norm_num [decay]
  let S := indexPrimes PartV.Q3
  have hp0 (p : ℕ) (hp : p ∈ S) : 0 ≤ Lodd p 64 ((p:ℝ)^(decay/18)) :=
    zero_le_one.trans (one_le_Lodd (three_le_of_mem_indexPrimes hp) (by norm_num) hz0 hz18)
  have hp (p : ℕ) (hin : p ∈ S) : Lodd p 64 ((p:ℝ)^(decay/18)) ≤ Real.exp (oddPrice p + 1/10^29) := by
    have h3 := three_le_of_mem_indexPrimes hin
    have hlt := mem_range.mp (mem_filter.mp hin).1
    have hz := z_range (by omega : 1 ≤ p) hlt.le
    have hu := IndexCert.Lodd_sub_one_le h3 hz.1 hz.2
    change Lodd p 64 _ - 1 ≤ oddPrice p + 1/10^29 at hu
    linarith [Real.add_one_le_exp (oddPrice p + 1/10^29)]
  have hclosed : ∏ p ∈ S, Lodd p 64 ((p:ℝ)^(decay/18)) ≤ Real.exp (∑ p ∈ S, (oddPrice p + 1/10^29)) := by
    rw [Real.exp_sum]
    exact prod_le_prod₀ hp0 hp
  have hcard : (S.card : ℝ) ≤ 19951586 := by
    exact_mod_cast ((card_filter_le _ _).trans (card_range _).le : S.card ≤ PartV.Q3)
  have hprod : ∏ p ∈ S, Lodd p 64 ((p:ℝ)^(decay/18)) ≤ Real.exp 0.225086593001 := by
    apply hclosed.trans (Real.exp_le_exp.mpr ?_)
    rw [sum_add_distrib, sum_const, nsmul_eq_mul]
    change ∑ p ∈ S, oddPrice p ≤ _ at h
    linarith
  have two0 := zero_le_one.trans (one_le_Ltwo (m := 64) (by norm_num) hz0 hz18)
  have all0 := prod_nonneg hp0
  have h1 := mul_le_mul two_price hprod all0 (by norm_num)
  have h2 := mul_le_mul scale_price h1 (mul_nonneg two0 all0) (by norm_num)
  have he := exp_upper 0.225086593001 1.252431164 (by decide +kernel)
  change (blockScale : ℝ) ^ (decay/36) * (Ltwo 64 ((2:ℝ)^(decay/18)) * ∏ p ∈ S, Lodd p 64 ((p:ℝ)^(decay/18))) ≤ _
  apply h2.trans
  norm_num at he ⊢
  linarith

end Sarkozy.RecordInduction.IndexMoment
