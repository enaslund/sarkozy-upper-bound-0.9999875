module

public import Supplement.SelectedUpperRootHistoricalInterpolation

/-! Integer powers can certify the upper end of a log-convex interpolant.
The exponent is rounded down before the decreasing endpoint prices are used. -/
@[expose] public section
namespace Sarkozy.HistoricalHigh.LowInterpolation

open Finset Extraction ExtractionK F3Kernel Labellings UpperCapsPaper SpectralD
open Supplement.AnchorPrice HistoricalForest

theorem power_receipt {x y q A B C : ℝ} {m l : ℕ} (hm : 0 < m) (hl : l ≤ m)
    (hx : 0 < x) (hxy : x < y) (hq : 0 < q) (hB : 0 < B) (hBA : B ≤ A) (hC : 0 < C)
    (fence : x^(m-l)*y^l ≤ q^m) (cost : A^(m-l)*B^l ≤ C^m) :
    let t := Real.log (q/x)/Real.log (y/x)
    A^(1-t)*B^t ≤ C := by
  intro t
  have hA := hB.trans_le hBA
  have hy := hx.trans hxy
  have hmR : 0 < (m:ℝ) := by exact_mod_cast hm
  have hd : 0 < Real.log (y/x) := Real.log_pos ((one_lt_div hx).mpr hxy)
  have hf := Real.log_le_log (mul_pos (pow_pos hx _) (pow_pos hy _)) fence
  rw [Real.log_mul (pow_ne_zero _ hx.ne') (pow_ne_zero _ hy.ne'),Real.log_pow,Real.log_pow,Real.log_pow,Nat.cast_sub hl] at hf
  have ht : (l:ℝ)/(m:ℝ) ≤ t := by
    apply (div_le_div_iff₀ hmR hd).mpr
    rw [Real.log_div hy.ne' hx.ne',Real.log_div hq.ne' hx.ne']
    linarith only [hf]
  have hc := Real.log_le_log (mul_pos (pow_pos hA _) (pow_pos hB _)) cost
  rw [Real.log_mul (pow_ne_zero _ hA.ne') (pow_ne_zero _ hB.ne'),Real.log_pow,Real.log_pow,Real.log_pow,Nat.cast_sub hl] at hc
  have hqcost : (1-(l:ℝ)/m)*Real.log A+((l:ℝ)/m)*Real.log B ≤ Real.log C := by
    apply (le_of_mul_le_mul_left · hmR)
    field_simp
    linarith only [hc]
  have hb := Real.log_le_log hB hBA
  apply (Real.log_le_log_iff (mul_pos (Real.rpow_pos_of_pos hA _) (Real.rpow_pos_of_pos hB _)) hC).mp
  rw [Real.log_mul (Real.rpow_pos_of_pos hA _).ne' (Real.rpow_pos_of_pos hB _).ne',
    Real.log_rpow hA,Real.log_rpow hB]
  linarith only [hqcost,mul_le_mul_of_nonpos_right ht (sub_nonpos.mpr hb)]

theorem price_le_geometric (c : Cut) (a b : Fin 19) {Q : ℝ}
    (hab : point a < point b) (hlo : point a ≤ Q) (hhi : Q ≤ point b) (k : ℕ) :
    let t := Real.log (Q/point a)/Real.log (point b/point a)
    price c a b Q k ≤ (cap c a k:ℝ)^(1-t)*(cap c b k:ℝ)^t := by
  let rec' : LeafRecordData (Fin 36) := ⟨0,Fin.elim0,∅,∅,fun _ => 0,fun _ => 0⟩
  have ha : 0 < point a := by
    unfold point
    exact_mod_cast (lt_of_lt_of_le (by norm_num : (0:ℚ) < 2^47) (ll20Anchors_sorted a).1)
  have hc (j) : 0 ≤ (cap c j k:ℝ) := by unfold cap; push_cast; positivity
  exact (gp_logconvex_coefficients_leaf c.graph c.sign 36 (decT (constants c).ET) ∅
    (fun _ => rec') (by simp) k ha hab hlo hhi rfl (anchor_ehat c a)
    (by simpa only [gpLeafCk,filter_empty,sum_empty] using hc a)
    (by simpa only [gpLeafCk,filter_empty,sum_empty] using hc b)).2

/-- Rounded rational endpoints and two algebraic power checks pay a physical
coefficient without evaluating any logarithm or nonintegral power in the kernel. -/
theorem price_le_of_powers (c : Cut) (a b : Fin 19) {Q A B C : ℝ} {m l : ℕ} (k : ℕ)
    (hab : point a < point b) (hlo : point a ≤ Q) (hhi : Q ≤ point b)
    (hA : (cap c a k:ℝ) ≤ A) (hB : (cap c b k:ℝ) ≤ B)
    (hm : 0 < m) (hl : l ≤ m) (hBp : 0 < B) (hBA : B ≤ A) (hC : 0 < C)
    (fence : (point a)^(m-l)*(point b)^l ≤ Q^m) (cost : A^(m-l)*B^l ≤ C^m) :
    price c a b Q k ≤ C := by
  have ha : 0 < point a := by
    unfold point
    exact_mod_cast (lt_of_lt_of_le (by norm_num : (0:ℚ) < 2^47) (ll20Anchors_sorted a).1)
  let t := Real.log (Q/point a)/Real.log (point b/point a)
  have hd := Real.log_pos ((one_lt_div ha).mpr hab)
  have ht0 : 0 ≤ t := div_nonneg (Real.log_nonneg ((one_le_div ha).mpr hlo)) hd.le
  have ht1 : t ≤ 1 := (div_le_one hd).mpr (Real.log_le_log (div_pos (ha.trans_le hlo) ha)
    (div_le_div_of_nonneg_right hhi ha.le))
  have hc (j) : 0 ≤ (cap c j k:ℝ) := by unfold cap; push_cast; positivity
  apply (price_le_geometric c a b hab hlo hhi k).trans
  exact (mul_le_mul (Real.rpow_le_rpow (hc a) hA (sub_nonneg.mpr ht1))
    (Real.rpow_le_rpow (hc b) hB ht0) (Real.rpow_nonneg (hc b) _) (Real.rpow_nonneg (hBp.le.trans hBA) _)).trans
      (power_receipt hm hl ha hab (ha.trans_le hlo) hBp hBA hC fence cost)

end Sarkozy.HistoricalHigh.LowInterpolation
