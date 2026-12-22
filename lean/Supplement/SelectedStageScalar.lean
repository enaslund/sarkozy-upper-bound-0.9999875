module

public import Supplement.SelectedStageData
public import Supplement.ChargeFixedExp
public import Supplement.LedgerInputs
public import Sarkozy.PaperNumbers.Costs

/-! Closing the two-tag series at the published decay, with outward-rounded
rational arithmetic. The exponentials use the proved fixed-point enclosure. -/

@[expose] public section

namespace Sarkozy.RecordInduction.Selected.StagePrice
open Finset Sarkozy.RecordExpansion
open ChargeIntervals.Fixed

private def delta : ℚ := 2 * (1814179 / 2000000000 - anchor) * 570

private theorem exp_checked (x q : ℚ) (h : below (exp (pt x)) q = true) :
    Real.exp (x:ℝ) ≤ (q:ℝ) := of_below (fits_exp (fits_point x)) h

set_option maxRecDepth 12000 in
theorem reprice_le : Real.exp (2*(decay-(anchor:ℝ))*570) ≤ (reprice:ℝ) := by
  have h := exp_checked delta reprice (by decide +kernel)
  simpa [delta, decay] using h

private def groupQ (d v : ℚ) (i : ℕ) : ℚ :=
  2 * d^i / i.factorial * ∑ l ∈ range i, v^l/l.factorial + (d*v)^i/(i.factorial:ℚ)^2

private def fourQ : ℚ :=
  ∑ i ∈ range 4, groupQ sharp variation (i+1) +
    2 * expVariation * sharp^5 / (120*(1-sharp/6)) +
    (sharp*variation)^5 / (14400*(1-sharp*variation/36))

private theorem cast_group (d v : ℚ) (i : ℕ) :
    (groupQ d v i : ℝ) = twoGroup d v i := by
  simp [groupQ, twoGroup]

set_option maxRecDepth 12000 in
private theorem four_le : twoTagUpper 4 (sharp:ℝ) (variation:ℝ) ≤ (series:ℝ) := by
  have he := exp_checked variation expVariation (by decide +kernel)
  have hd : (0:ℝ) ≤ sharp := by norm_num [sharp]
  have hden : (0:ℝ) ≤ 120*(1-(sharp:ℝ)/6) := by norm_num [sharp]
  have hc : fourQ ≤ series := by decide +kernel
  apply le_trans _ (show (fourQ:ℝ) ≤ (series:ℝ) by exact_mod_cast hc)
  unfold twoTagUpper fourQ
  push_cast
  simp only [cast_group]
  norm_num only [Nat.factorial_succ, Nat.factorial_zero, Nat.cast_ofNat, Nat.cast_one,
    Nat.reduceAdd, Nat.reduceMul, Nat.reducePow, Nat.cast_mul, one_mul, mul_one, OfNat.ofNat] at *
  gcongr

set_option maxRecDepth 12000 in
theorem scalar_bounds {P U : ℝ} {d v : Fin 2 → ℝ} (hP : P ≤ (stageLog:ℝ)) (hU : U ≤ (gramLog:ℝ))
    (hd0 : ∀ j, 0 ≤ d j) (hv0 : ∀ j, 0 ≤ v j)
    (hd : ∀ j, d j ≤ (sharp:ℝ)) (hv : ∀ j, v j ≤ (variation:ℝ)) :
    Real.exp P * tagSeries d v ≤ (LedgerInputs.limits .firstStage).hi ∧
    Real.exp U * (1 + tagSeries d v) ≤ (LedgerInputs.limits .bracket).hi := by
  have h1 : (sharp:ℝ) < (4:ℕ)+2 := by norm_num [sharp]
  have h2 : (sharp:ℝ)*variation < ((4:ℝ)+2)^2 := by norm_num [sharp,variation]
  have hT : tagSeries d v ≤ (series:ℝ) := calc
    _ ≤ tagSeries (fun _ : Fin 2 => (sharp:ℝ)) (fun _ => (variation:ℝ)) := tagSeries_mono hd0 hv0 hd hv
    _ = _ := Sarkozy.PaperNumbers.tagSeries_fin_two _ _
    _ ≤ _ := tagSeries_two_le (by norm_num [sharp]) (by norm_num [variation]) 4 h1 h2
    _ ≤ _ := four_le
  have hs := (Real.exp_le_exp.mpr hP).trans (exp_checked stageLog expStage (by decide +kernel))
  have hg := (Real.exp_le_exp.mpr hU).trans (exp_checked gramLog expGram (by decide +kernel))
  have hn := tagSeries_nonneg hd0 hv0
  have hL : expStage*series ≤ (LedgerInputs.limits .firstStage).hi := by decide +kernel
  have hB : expGram*(1+series) ≤ (LedgerInputs.limits .bracket).hi := by decide +kernel
  exact ⟨(mul_le_mul hs hT hn (by norm_num [expStage])).trans (by exact_mod_cast hL),
    (mul_le_mul hg (add_le_add_right hT 1) (by linarith) (by norm_num [expGram])).trans
      (by exact_mod_cast hB)⟩

end Sarkozy.RecordInduction.Selected.StagePrice
