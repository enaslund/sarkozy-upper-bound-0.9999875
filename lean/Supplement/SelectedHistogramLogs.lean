module

public import Supplement.SelectedHistogramLogsKernel
public import Sarkozy.AnalyticCells.Logs
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Integer certificates for the logarithmic ceilings used to form the greedy blocks. -/

@[expose] public section

namespace Sarkozy.RecordInduction.Selected.StagePrice.HistLogs

open Finset Sarkozy.AnalyticCells

private theorem odd_dvd (i : ℕ) (hi : i < 22) : 2*i+1 ∣ common :=
  (show ∀ j : Fin 22, 2*j.val+1 ∣ common by decide +kernel) ⟨i, hi⟩

private theorem natSum_eq (f : ℕ → ℕ) (n : ℕ) : natSum f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [natSum]
  | succ n ih => rw [natSum, ih, Finset.sum_range_succ]

private theorem series_eq (x y : ℕ) (hy : 0 < y) :
    (numerator x y : ℝ) / (common*y^44 : ℕ) =
    ∑ i ∈ range 22, ((x:ℝ)/y)^(2*i+1) / (2*(i:ℝ)+1) := by
  have hyr : (0:ℝ) < y := by exact_mod_cast hy
  have hcm : (0:ℝ) < common := by norm_num [common]
  unfold numerator
  rw [natSum_eq]
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  have hd : ((common / (2*i+1):ℕ):ℝ) * (2*(i:ℝ)+1) = common := by
    exact_mod_cast Nat.div_mul_cancel (odd_dvd i hi')
  have hpow : (y:ℝ)^44 = (y:ℝ)^(44-(2*i+1)) * (y:ℝ)^(2*i+1) := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have hc : ((common / (2*i+1):ℕ):ℝ) ≠ 0 := by
    intro hz
    rw [hz,zero_mul] at hd
    linarith
  rw [div_pow,hpow,← hd]
  field_simp [hc]
  simp only [show 44-(2*i+1) = 43-2*i by omega]

theorem log_interval {n : ℕ} (hn : 0 < n) :
    (loUnits n:ℝ) / (10^25 * denominator n : ℕ) ≤ Real.log n ∧
    Real.log n ≤ (hiUnits n:ℝ) / (10^25 * denominator n : ℕ) := by
  let a := factor n
  let t : ℝ := ((n:ℝ)-a)/(n+a)
  have ha : 0 < a := by dsimp [a,factor]; positivity
  have han : a ≤ n := Nat.log2_self_le hn.ne'
  have hn2 : n < 2*a := by
    simpa [a,factor,pow_succ,mul_comm] using (Nat.lt_log2_self (n:=n))
  have hap : (0:ℝ) < a := by exact_mod_cast ha
  have hnp : (0:ℝ) < n := by exact_mod_cast hn
  have han' : (a:ℝ) ≤ n := by exact_mod_cast han
  have hn2' : (n:ℝ) < 2*a := by exact_mod_cast hn2
  have hden : (0:ℝ) < n+a := by positivity
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr han') hden.le
  have ht3 : t ≤ 1/3 := by
    dsimp [t]
    apply (div_le_iff₀ hden).mpr
    linarith
  have hu : t < 1 := by linarith
  have hratio : (1+t)/(1-t) = (n:ℝ)/a := by
    apply (div_eq_div_iff (by linarith : 1-t ≠ 0) hap.ne').mpr
    dsimp [t]
    field_simp
    ring
  have hla : Real.log (a:ℝ) = n.log2 * Real.log 2 := by simp [a,factor,Real.log_pow]
  have hl := Real.sum_range_le_log_div ht hu 22
  have hh := Real.log_div_le_sum_range_add ht hu 22
  rw [hratio,Real.log_div hnp.ne' hap.ne',hla] at hl hh
  have hs : (logNumer n:ℝ)/(denominator n:ℕ) =
      ∑ i ∈ range 22, t^(2*i+1)/(2*(i:ℝ)+1) := by
    have h := series_eq (n-a) (n+a) (by omega)
    simpa only [logNumer,denominator,a,Nat.cast_add,Nat.cast_sub han,t] using h
  rw [← hs] at hl hh
  have hsq : t^2 ≤ (1/3:ℝ)^2 := pow_le_pow_left₀ ht ht3 2
  have hpow : t^45 ≤ (1/3:ℝ)^45 := pow_le_pow_left₀ ht ht3 45
  have htail : t^45 / (1-t^2) ≤ 1/(2*10^20:ℝ) := by
    apply (div_le_iff₀ (by nlinarith : 0 < 1-t^2)).mpr
    nlinarith
  have hlog2lo := mul_le_mul_of_nonneg_left log_two_mem.1 (Nat.cast_nonneg (α:=ℝ) n.log2)
  have hlog2hi := mul_le_mul_of_nonneg_left log_two_mem.2 (Nat.cast_nonneg (α:=ℝ) n.log2)
  norm_num [l2lo,l2hi] at hlog2lo hlog2hi
  change 1/2 * (Real.log n - n.log2 * Real.log 2) ≤
    (logNumer n:ℝ) / (denominator n:ℕ) + t^45 / (1-t^2) at hh
  have hd : (0:ℝ) < denominator n := by
    dsimp [denominator,common]
    positivity
  have hlo : (loUnits n:ℝ) / (10^25 * denominator n : ℕ) =
     (n.log2:ℝ)*(6931471805599453094172321/10^25) + 2*((logNumer n:ℝ)/denominator n) := by
    unfold loUnits
    push_cast
    field_simp
    ring
  have hhi : (hiUnits n:ℝ) / (10^25 * denominator n : ℕ) =
     (n.log2:ℝ)*(6931471805599453094172322/10^25) + 2*((logNumer n:ℝ)/denominator n) + 1/10^20 := by
    unfold hiUnits
    push_cast
    field_simp
    ring
  rw [hlo,hhi]
  constructor <;> linarith

theorem check_sound {n w : ℕ} (hc : check n w = true) :
    ⌈(2:ℝ)^40 * Real.log n⌉₊ = w := by
  obtain ⟨hn,hw,hl,hh⟩ := of_decide_eq_true hc
  have hdn : 0 < denominator n := Nat.mul_pos (by decide : 0 < common)
    (pow_pos (Nat.add_pos_left hn _) _)
  have hd : (0:ℝ) < (10^25 * denominator n : ℕ) := by
    exact_mod_cast Nat.mul_pos (by decide : 0 < 10^25) hdn
  have h := log_interval hn
  apply (Nat.ceil_eq_iff hw.ne').mpr
  constructor
  · have hl' : ((w-1:ℕ):ℝ) * (10^25 * denominator n : ℕ) < (2:ℝ)^40 * loUnits n := by
      exact_mod_cast hl
    exact (lt_div_iff₀ hd |>.2 hl').trans_le (by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left h.1 (by norm_num))
  · have hh' : (2:ℝ)^40 * hiUnits n ≤ (w:ℝ) * (10^25 * denominator n : ℕ) := by
      exact_mod_cast hh
    apply le_trans (mul_le_mul_of_nonneg_left h.2 (by positivity : (0:ℝ) ≤ 2^40))
    rw [← mul_div_assoc]
    exact (div_le_iff₀ hd).mpr hh'

end Sarkozy.RecordInduction.Selected.StagePrice.HistLogs
