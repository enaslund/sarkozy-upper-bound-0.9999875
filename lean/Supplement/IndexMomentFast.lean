module

public import Supplement.IndexMomentPrefix
public import Supplement.IndexMomentNumbers

/-! Integer upper bounds for the prices of the finite index moment. Clearing the
common denominator of the logarithm series avoids rational normalization at every
power. The final integer divisions round upwards. -/

@[expose] public section

namespace Sarkozy.RecordInduction.IndexMoment

private theorem log_ratio {x y : ℕ} (h : x < y) :
    mantissaLogHi ((x:ℚ)/y) = (logNumerator x y : ℚ)/logDenominator x y := by
  have hsq : x^2 < y^2 := Nat.pow_lt_pow_left h (by decide)
  have hy : (y:ℚ) ≠ 0 := by exact_mod_cast (show y ≠ 0 by omega)
  have hxy : (x:ℚ)^2 < (y:ℚ)^2 := by exact_mod_cast hsq
  have hden : (y:ℚ)^2 - (x:ℚ)^2 ≠ 0 := by linarith
  have ht : 1 - ((x:ℚ)/y)^2 ≠ 0 := by
    rw [div_pow]
    intro e
    have := (div_eq_one_iff_eq (pow_ne_zero 2 hy)).mp (show (x:ℚ)^2/y^2 = 1 by linarith)
    linarith
  unfold mantissaLogHi logNumerator logDenominator logPolynomial
  rw [Nat.cast_mul, Nat.cast_mul]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_sub hsq.le, Nat.cast_ofNat]
  norm_num [Finset.sum_range_succ]
  field_simp
  ring

private theorem ceilDiv_spec (a b : ℕ) (hb : 0 < b) :
    (a:ℚ) / b ≤ (IndexCert.ceilDiv a b : ℚ) := by
  apply (div_le_iff₀ (by exact_mod_cast hb)).mpr
  exact_mod_cast IndexCert.le_ceilDiv_mul a b hb

theorem roundedLog_le_logUnits {p : ℕ} (hp : 0 < p) :
    roundedLogHi p ≤ (logUnits p : ℚ) / 10^12 := by
  let a := 2 ^ p.log2
  have ha : 0 < a := by positivity
  have hap : a ≤ p := Nat.log2_self_le hp.ne'
  have hx : p-a < p+a := by omega
  have hsq : (p-a)^2 < (p+a)^2 := Nat.pow_lt_pow_left hx (by decide)
  have hd : 0 < logDenominator (p-a) (p+a) := by
    unfold logDenominator
    exact Nat.mul_pos (by positivity) (by omega)
  apply div_le_div_of_nonneg_right _ (by norm_num)
  change (↑⌈(10:ℚ)^12 * logHi p⌉₊ : ℚ) ≤ ↑(logUnits p)
  exact_mod_cast (show ⌈(10:ℚ)^12 * logHi p⌉₊ ≤ logUnits p from Nat.ceil_le.mpr (by
    unfold logUnits logHi
    change 10^12 * ((p.log2:ℚ)*0.6931471808 +
      mantissaLogHi (((p:ℚ)-a)/(p+a))) ≤ _
    rw [← Nat.cast_sub hap, ← Nat.cast_add, log_ratio hx]
    have hc := ceilDiv_spec (10^12 * logNumerator (p-a) (p+a)) (logDenominator (p-a) (p+a)) hd
    push_cast at hc ⊢
    rw [mul_div_assoc] at hc
    dsimp only [a] at *
    linarith only [hc]))

private theorem expPoly_le_ceil (n d : ℕ) (hdnat : 0 < d) :
    expPoly ((n:ℚ)/d) ≤ 1 + (IndexCert.ceilDiv
      (10^24 * (6*n*d^3 + 3*n^2*d^2 + n^3*d + 6*n^4)) (6*d^4) : ℚ)/10^24 := by
  have hd : (0:ℚ) < d := by exact_mod_cast hdnat
  have hc := ceilDiv_spec (10^24 * (6*n*d^3 + 3*n^2*d^2 + n^3*d + 6*n^4)) (6*d^4)
    (by positivity)
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] at hc
  calc
    _ = 1 + (10^24 * (6*(n:ℚ)*d^3 + 3*(n:ℚ)^2*d^2 + (n:ℚ)^3*d + 6*(n:ℚ)^4) / (6*(d:ℚ)^4))/10^24 := by
      unfold expPoly
      field_simp
      ring
    _ ≤ _ := add_le_add_right (div_le_div_of_nonneg_right hc (by norm_num)) _

private theorem expPoly_mono {a b : ℚ} (ha : 0 ≤ a) (h : a ≤ b) :
    expPoly a ≤ expPoly b := by
  unfold expPoly
  gcongr

private theorem zHi_le_increment {p : ℕ} (hp : 0 < p) :
    zHi p ≤ 1 + (incrementUnits p : ℚ)/10^24 := by
  let a := betaQ * min 16.9 (roundedLogHi p)
  let n := expNumerator p
  let d := expDenominator
  have hd : (0:ℚ) < d := by norm_num [d, expDenominator]
  have ha : 0 ≤ a := by
    have h := Nat.cast_nonneg (α:=ℚ) ⌈10^12 * logHi p⌉₊
    dsimp [a, betaQ, roundedLogHi]
    positivity
  have harg : a ≤ (n:ℚ)/d := by
    have hh := min_le_min_left (16.9:ℚ) (roundedLog_le_logUnits hp)
    dsimp [n, expNumerator, d, expDenominator, a, betaQ]
    rw [Nat.cast_mul, Nat.cast_min]
    push_cast
    have hm : min (16.9:ℚ) (↑(logUnits p)/10^12) = min 16900000000000 (↑(logUnits p):ℚ)/10^12 := by
      rw [← min_div_div_right (by norm_num : (0:ℚ) ≤ 10^12)]
      norm_num
    rw [hm] at hh
    linarith only [hh]
  have hpoly := expPoly_mono ha harg
  have hraw := expPoly_le_ceil n d (by decide : 0 < expDenominator)
  unfold zHi incrementUnits
  change min (1000857/10^6 : ℚ) (expPoly a) ≤ 1 + (↑(min (857*10^18)
    (IndexCert.ceilDiv (10^24 * (6*n*d^3 + 3*n^2*d^2 + n^3*d + 6*n^4)) (6*d^4))) : ℚ)/10^24
  rw [Nat.cast_min, ← min_div_div_right (by norm_num : (0:ℚ) ≤ 10^24), add_min]
  exact min_le_min (by norm_num) (hpoly.trans hraw)

theorem priceUnits_le_integerPrice {p : ℕ} (hp : 3 ≤ p) : priceUnits p ≤ integerPrice p := by
  let u := incrementUnits p
  let s := (p * (10^12)^2).sqrt + 1
  let z := zHi p
  have hzu : z ≤ 1 + (u:ℚ)/10^24 := zHi_le_increment (by omega)
  have hu : u ≤ 857 * 10^18 := min_le_left _ _
  have hpq : (3:ℚ) ≤ p := by exact_mod_cast hp
  have huq : (u:ℚ) ≤ 857 * 10^18 := by exact_mod_cast hu
  have hsub : u < (p-1)*10^24 := by
    have : 2 * 10^24 ≤ (p-1)*10^24 := Nat.mul_le_mul_right _ (by omega)
    omega
  have hpos : 0 < (p-1)*10^24-u := by omega
  have hz : 0 < (p:ℚ)-z := by linarith
  have hz' : 0 < (p:ℚ)-(1+(u:ℚ)/10^24) := by linarith
  have hs : p.ratSqrt (10^12) + 1/10^12 = (s:ℚ)/10^12 := by
    dsimp [Nat.ratSqrt, s]
    push_cast
    ring
  have hnum : 0 ≤ ((u:ℚ)/10^24) * ((s:ℚ)/10^12) := by positivity
  have hprice : (z-1)*((s:ℚ)/10^12)/((p:ℚ)-z) ≤
      ((u:ℚ)/10^24)*((s:ℚ)/10^12)/((p:ℚ)-(1+(u:ℚ)/10^24)) := by
    apply div_le_div₀ hnum _ hz' (by linarith)
    apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  apply Nat.ceil_le.mpr
  change 10^18 * ((z-1)*(p.ratSqrt (10^12)+1/10^12)/((p:ℚ)-z)) ≤ _
  rw [hs]
  have hc := ceilDiv_spec (10^6*u*s) ((p-1)*10^24-u) hpos
  simp only [Nat.cast_sub hsub.le, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one] at hc
  apply (mul_le_mul_of_nonneg_left hprice (by norm_num : (0:ℚ) ≤ 10^18)).trans
  have hdenq : (0:ℚ) < ((p:ℚ)-1)*10^24-u := by linarith
  calc
    _ = 10^6 * (u:ℚ) * s / (((p:ℚ)-1)*10^24-u) := by
      rw [← mul_div_assoc]
      apply (div_eq_div_iff hz'.ne' hdenq.ne').mpr
      ring
    _ ≤ _ := hc

end Sarkozy.RecordInduction.IndexMoment
