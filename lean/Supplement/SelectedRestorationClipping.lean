module

public import Sarkozy.Variance.NonrootMass
public import Sarkozy.MiddleRecords.PieceCompletion
public import Mathlib.Analysis.Complex.Exponential

/-! The restoration in Certificate 24.19 is clipped before the closing
regime is tested. Four occurrences of piece 1 have a strictly negative
raw margin already at the baseline exponent. -/
@[expose] public section

namespace Sarkozy.RecordInduction.Selected.Restoration

open Finset Sarkozy.PartV Sarkozy.MiddleRecords

def clipped (cap h : ℝ) : ℝ := max 0 (1-(cap-1)*h)

/-- Inflation preserves the clipped regime on both branches, including zero. -/
theorem inflated (cap h δ : ℝ) (hc : 0 ≤ cap) (hh : 0 ≤ h) (hd : 0 ≤ δ)
    (gate : clipped cap h ≤ cap/2) :
    0 ≤ clipped ((1+δ)*cap) h ∧ clipped ((1+δ)*cap) h ≤ clipped cap h ∧
      clipped ((1+δ)*cap) h ≤ (1+δ)*cap/2 := by
  have raised : cap ≤ (1+δ)*cap := by nlinarith [mul_nonneg hd hc]
  have lower : clipped ((1+δ)*cap) h ≤ clipped cap h := by
    apply max_le_max_left
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right (sub_le_sub_right raised 1) hh) 1
  exact ⟨le_max_left .., lower, (lower.trans gate).trans (by linarith)⟩

/-- The three restoration expressions in the positive branch, extended to
zero by the clipped margin. -/
noncomputable def gain (cap h M χ : ℝ) : ℝ :=
  let l := clipped cap h
  max (l/M) (max (l-cap/2*√χ) (2*l^2 / (2*l+cap*χ+√(χ*(4*l*(cap-l)+cap^2*χ)))))

theorem gain_range {cap h M χ : ℝ} (hc : 0 ≤ cap) (hM : 1 ≤ M) (hχ : 0 ≤ χ) :
    0 ≤ gain cap h M χ ∧ gain cap h M χ ≤ clipped cap h := by
  let l := clipped cap h
  have hl : 0 ≤ l := le_max_left ..
  have first : l/M ≤ l := (div_le_iff₀ (by linarith)).2 (by nlinarith [mul_nonneg hl (sub_nonneg.mpr hM)])
  unfold gain
  refine ⟨le_trans (div_nonneg hl (by linarith)) (le_max_left ..), max_le first (max_le ?_ ?_)⟩
  · exact sub_le_self _ (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
  · change 2*l^2 / (2*l+cap*χ+√(χ*(4*l*(cap-l)+cap^2*χ))) ≤ l
    rcases hl.eq_or_lt with zero | pos
    · simp [←zero]
    · have h0 := mul_nonneg hc hχ
      have h1 := Real.sqrt_nonneg (χ*(4*l*(cap-l)+cap^2*χ))
      apply (div_le_iff₀ (by linarith)).2
      nlinarith only [mul_nonneg hl (add_nonneg h0 h1)]

theorem gain_zero {cap h M χ : ℝ} (hc : 0 ≤ cap) (hM : 1 ≤ M) (hχ : 0 ≤ χ)
    (raw : 1-(cap-1)*h ≤ 0) : gain cap h M χ = 0 := by
  have H := gain_range (h:=h) hc hM hχ
  rw [clipped,max_eq_left raw] at H
  exact le_antisymm H.2 H.1

/-- The rational cap entered for the first greedy piece at the baseline. -/
def firstLog : ℚ := 9135105/16384
def baseline : ℚ := 5422587/6103515625
def firstRadius : ℚ := 1 / (CompletionData.record 0).start.sqrt

private def massQ : ℚ :=
  let R := CompletionData.record 0
  let r := firstRadius
  (5*R.wD+R.vL)*r + (6*R.wR+5*R.vD)*r^2 + (2*R.wC+6*R.vR)*r^3 + 2*R.vC*r^4

theorem first_mass : (0.0067231 : ℝ) < midPoly (pieceWeights 0) (firstRadius:ℝ)-1 := by
  have h : (0.0067231 : ℚ) < massQ := by decide +kernel
  have eq : midPoly (pieceWeights 0) (firstRadius:ℝ)-1 = (massQ : ℝ) := by
    rw [Variance.nonroot_mass_eq]
    dsimp only [pieceWeights,CompletionRecord.weights,CompletionRecord.w,CompletionRecord.v,massQ]
    push_cast
    ring
  rw [eq]
  exact (by norm_num : (0.0067231 : ℝ) = ((0.0067231 : ℚ) : ℝ)).trans_lt (Rat.cast_lt.mpr h)

private def firstExpArgument : ℚ := 8*baseline*firstLog

private theorem cap_lower : (52.56 : ℝ) < Real.exp (firstExpArgument : ℝ) := by
  have low : (52.56 : ℚ) < ∑ j ∈ range 12, firstExpArgument^j / (Nat.factorial j : ℚ) := by decide +kernel
  have high := Real.sum_le_exp_of_nonneg (x := (firstExpArgument:ℝ)) (by norm_num [firstExpArgument,baseline,firstLog]) 12
  have hq : ((52.56 : ℚ) : ℝ) < ((∑ j ∈ range 12, firstExpArgument^j / (Nat.factorial j : ℚ) : ℚ) : ℝ) :=
    Rat.cast_lt.mpr low
  push_cast at hq
  exact hq.trans_le high

/-- Any larger certified piece bound and exponent only decrease this raw margin. -/
theorem first_quartic_raw {a h : ℝ} (ha : (baseline : ℝ) ≤ a)
    (hh : midPoly (pieceWeights 0) (firstRadius:ℝ)-1 ≤ h) :
    1 - (Real.exp (8*a*(firstLog:ℝ))-1)*((1+h)^4-1) < -0.4006 := by
  have hlog : (0:ℝ) ≤ firstLog := by norm_num [firstLog]
  have e := cap_lower.trans_le (Real.exp_le_exp.mpr (show (firstExpArgument : ℝ) ≤ 8*a*(firstLog:ℝ) by
    unfold firstExpArgument
    push_cast
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (by norm_num)) hlog))
  have h1 : (0.0067231 : ℝ) ≤ h := (first_mass.trans_le hh).le
  have h4 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1+0.0067231) (add_le_add_right h1 1) 4
  have bound := mul_le_mul (sub_le_sub_right e.le 1) (sub_le_sub_right h4 1)
    (by norm_num : (0:ℝ) ≤ (1+0.0067231)^4-1) (by linarith : 0 ≤ Real.exp (8*a*(firstLog:ℝ))-1)
  linarith only [bound]

theorem first_quartic_clipped (a : ℝ) (ha : (baseline : ℝ) ≤ a) :
    clipped (Real.exp (8*a*(firstLog:ℝ))) ((1+(midPoly (pieceWeights 0) (firstRadius:ℝ)-1))^4-1) = 0 := by
  unfold clipped
  exact max_eq_left (le_of_lt ((first_quartic_raw ha le_rfl).trans (by norm_num)))

end Sarkozy.RecordInduction.Selected.Restoration
