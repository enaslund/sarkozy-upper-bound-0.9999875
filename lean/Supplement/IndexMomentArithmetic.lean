module

public import Supplement.IndexMomentBounds
public import Mathlib.Analysis.Rat.NatSqrt.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! Rational upper estimates for the odd-prime index prices. Each price is rounded
up to integer units before summation. The logarithm is range-reduced by a power
of two and bounded by nine terms of its atanh expansion and a geometric tail. -/

@[expose] public section

namespace Sarkozy.RecordInduction.IndexMoment

open Finset Sarkozy.PartVLaws Sarkozy.MainTarget

def mantissaLogHi (x : ℚ) : ℚ :=
  2 * ((∑ i ∈ range 9, x ^ (2*i+1) / (2*(i:ℚ)+1)) + x^19 / (1-x^2))

def logHi (p : ℕ) : ℚ :=
  let k := p.log2
  let a := (2^k : ℕ)
  let t := ((p:ℚ)-a)/(p+a)
  k * 0.6931471808 + mantissaLogHi t

theorem log_le_logHi {p : ℕ} (hp : 0 < p) : Real.log p ≤ (logHi p : ℝ) := by
  let k := p.log2
  let a := (2^k : ℕ)
  let t := ((p:ℝ)-a)/(p+a)
  have ha : 0 < a := by positivity
  have haf : (0:ℝ) < a := by exact_mod_cast ha
  have hpf : (0:ℝ) < p := by exact_mod_cast hp
  have hap : (a:ℝ) ≤ p := by exact_mod_cast Nat.log2_self_le hp.ne'
  have hden : (0:ℝ) < p+a := by positivity
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hap) hden.le
  have hu : t < 1 := (div_lt_iff₀ hden).mpr (by linarith)
  have hratio : (1+t)/(1-t) = (p:ℝ)/a := by
    apply (div_eq_div_iff (by linarith : 1-t ≠ 0) haf.ne').mpr
    dsimp [t]
    field_simp
    ring
  have h := Real.log_div_le_sum_range_add ht hu 9
  rw [hratio, Real.log_div hpf.ne' haf.ne'] at h
  have hla : Real.log (a:ℝ) = k * Real.log 2 := by simp [a, Real.log_pow]
  rw [hla] at h
  have h2 := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg (α:=ℝ) k)
  unfold logHi mantissaLogHi
  push_cast
  have hh : Real.log p ≤ (k:ℝ) * 0.6931471808 +
      2 * ((∑ i ∈ range 9, t ^ (2*i+1) / (2*(i:ℝ)+1)) + t^19 / (1-t^2)) := by linarith
  simpa only [t, a, k, Nat.cast_pow, Nat.cast_ofNat] using hh

/-- Round the logarithm before taking fourth powers to keep the rational
denominators small throughout the full prime sum. -/
def roundedLogHi (p : ℕ) : ℚ := (⌈10^12 * logHi p⌉₊ : ℚ) / 10^12

theorem logHi_le_roundedLogHi (p : ℕ) : logHi p ≤ roundedLogHi p := by
  apply (le_div_iff₀ (by norm_num : (0:ℚ) < 10^12)).mpr
  rw [mul_comm]
  exact Nat.le_ceil _

def betaQ : ℚ := 1814179 / 36000000000

def expPoly (x : ℚ) : ℚ := 1 + x + x^2/2 + x^3/6 + x^4

def zHi (p : ℕ) : ℚ := min (1000857/10^6) (expPoly (betaQ * min 16.9 (roundedLogHi p)))

theorem z_le_zHi {p : ℕ} (hp : 1 ≤ p) (hq : p ≤ PartV.Q3) :
    (p:ℝ)^(decay/18) ≤ (zHi p : ℝ) := by
  rw [zHi, Rat.cast_min]
  apply le_min
  · have h := (z_range hp hq).2
    norm_num [IndexCert.Zhat] at h ⊢
    exact h
  let y := betaQ * min 16.9 (roundedLogHi p)
  have hβ : (betaQ:ℝ) = decay/18 := by norm_num [betaQ, decay]
  have hpos : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hrounded : (logHi p : ℝ) ≤ (roundedLogHi p : ℝ) := by exact_mod_cast logHi_le_roundedLogHi p
  have hlog := le_min (log_range (by omega : 0 < p) hq) ((log_le_logHi (by omega : 0 < p)).trans hrounded)
  have hlog0 : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp)
  have hy : Real.log p * (decay/18) ≤ (y:ℝ) := by
    dsimp [y]
    push_cast
    rw [hβ, mul_comm]
    exact mul_le_mul_of_nonneg_left hlog (by norm_num [decay] : 0 ≤ decay/18)
  have hy0 : 0 ≤ (y:ℝ) := (mul_nonneg hlog0 (by norm_num [decay] : 0 ≤ decay/18)).trans hy
  have hy1 : (y:ℝ) ≤ 1 := by
    dsimp [y]
    push_cast
    have h := mul_le_mul_of_nonneg_left (min_le_left (16.9:ℝ) (roundedLogHi p)) (show 0 ≤ (betaQ:ℝ) by norm_num [betaQ])
    norm_num [betaQ] at h ⊢
    linarith
  rw [Real.rpow_def_of_pos hpos]
  apply (Real.exp_le_exp.mpr hy).trans
  have he := Real.exp_bound' hy0 hy1 (by decide : 0 < 4)
  norm_num [Finset.sum_range_succ, Nat.factorial] at he
  change Real.exp (y:ℝ) ≤ (expPoly y : ℝ)
  unfold expPoly
  push_cast
  linarith [pow_nonneg hy0 4]

def priceUnits (p : ℕ) : ℕ :=
  let z := zHi p
  let s := p.ratSqrt (10^12) + 1/10^12
  ⌈10^18 * ((z-1)*s/(p-z))⌉₊

theorem oddPrice_le_units {p : ℕ} (hp : 3 ≤ p) (hq : p ≤ PartV.Q3) :
    oddPrice p ≤ (priceUnits p : ℝ)/10^18 := by
  let z := (p:ℝ)^(decay/18)
  let u := zHi p
  let s := p.ratSqrt (10^12) + (1:ℚ)/10^12
  have hz0 : 1 ≤ z := (z_range (by omega : 1 ≤ p) hq).1
  have hu : z ≤ (u:ℝ) := z_le_zHi (by omega) hq
  have hus : (u:ℝ) ≤ 1.000857 := by
    change ((min _ _ : ℚ) : ℝ) ≤ _
    rw [Rat.cast_min]
    exact (min_le_left _ _).trans (by norm_num)
  have hp3 : (3:ℝ) ≤ p := by exact_mod_cast hp
  have hden : 0 < (p:ℝ)-u := by linarith
  have hs : Real.sqrt p ≤ (s:ℝ) := by
    have h := (Nat.realSqrt_lt_ratSqrt_add_inv_prec p (by decide : 0 < 10^12)).le
    dsimp [s]
    push_cast
    exact_mod_cast h
  have hc := Nat.le_ceil (10^18 * ((u-1)*s/(p-u)) : ℚ)
  change _ ≤ (priceUnits p : ℚ) at hc
  have hc' : (10:ℝ)^18 * (((u:ℝ)-1)*(s:ℝ)/((p:ℝ)-u)) ≤ (priceUnits p:ℝ) := by exact_mod_cast hc
  apply (le_div_iff₀ (by norm_num)).mpr
  change ((z-1)*Real.sqrt p / ((p:ℝ)-z)) * _ ≤ _
  rw [mul_comm]
  apply le_trans _ hc'
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact div_le_div₀ (mul_nonneg (by linarith) ((Real.sqrt_nonneg _).trans hs))
    (mul_le_mul (by linarith) hs (Real.sqrt_nonneg _) (by linarith)) hden (by linarith)

/-- A single inequality of natural numbers implies the physical moment bound
against every enclosed ledger permitted by the public closing inputs. -/
theorem moment_of_unit_sum {d : LedgerInputs.Channel → ℝ} (hd : LedgerInputs.Enclosed d)
    (h : ∑ p ∈ indexPrimes PartV.Q3, priceUnits p ≤ 225086593000000000) :
    paperRIAt decay ≤ d .moment := by
  apply (moment_of_odd_prices ?_).trans
  · have hh := LedgerInputs.lower hd .moment 1.25293730802 (by decide +kernel)
    norm_num at hh ⊢
    exact hh
  · apply (sum_le_sum fun p hp => oddPrice_le_units (three_le_of_mem_indexPrimes hp)
      (mem_range.mp (mem_filter.mp hp).1).le).trans
    rw [← sum_div]
    have hu : (↑(∑ p ∈ indexPrimes PartV.Q3, priceUnits p):ℝ) ≤ 225086593000000000 := by exact_mod_cast h
    push_cast at hu
    linarith

end Sarkozy.RecordInduction.IndexMoment
