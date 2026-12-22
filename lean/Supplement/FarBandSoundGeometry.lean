module

public import Supplement.LowBandSound

/-! The real quantities carried between consecutive cells of the geometric grid.
The same width and radius multiplier work at a cardinality change. -/

@[expose] public section

namespace Sarkozy.RecordInduction.ChargeIntervals.Fixed

open Sarkozy.NumericalFields Sarkozy.PaperNumbers Sarkozy.HsumProof Sarkozy.Misc Sarkozy.PartV

noncomputable abbrev bandWidth (k : Fin 310) : ℝ :=
  (Real.log (bandOf k).2 - Real.log (bandOf k).1) / bandN k

noncomputable abbrev cellRadius (k : Fin 310) (j : ℕ) : ℝ := (Real.sqrt (bx k j))⁻¹

theorem cellRadius_eq (k : Fin 310) (j : ℕ) :
    cellRadius k j = Real.exp (-(logX k j) / 2) := by
  have hp : 0 < bx k j := zero_lt_one.trans (one_lt_bx k j)
  rw [cellRadius, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hp, ← Real.exp_neg]
  congr 1
  ring

theorem logX_succ (k : Fin 310) (j : ℕ) : logX k (j+1) = logX k j + bandWidth k := by
  linarith only [UpperPrice.log_bx_step k j]

theorem cellRadius_succ (k : Fin 310) (j : ℕ) :
    cellRadius k (j+1) = cellRadius k j * Real.exp (-(bandWidth k) / 2) := by
  rw [cellRadius_eq, cellRadius_eq, ← Real.exp_add, logX_succ k j]
  congr 1
  ring

/-- The carried price assumes the same run cardinality until the block ends. -/
noncomputable abbrev runPrice (k : Fin 310) (n j : ℕ) : ℝ :=
  Real.exp (2 * decay * n * logX k (j+1))

theorem runPrice_succ (k : Fin 310) (n j : ℕ) :
    runPrice k n (j+1) = runPrice k n j * Real.exp (2 * decay * n * bandWidth k) := by
  change Real.exp _ = Real.exp _ * Real.exp _
  rw [← Real.exp_add, logX_succ k (j+1)]
  congr 1
  ring

theorem cellRadius_eighth (k : Fin 310) (j : ℕ) :
    Real.exp (-(logX k j) / 8) ^ 4 = cellRadius k j := by
  rw [← Real.exp_nat_mul, cellRadius_eq]
  congr 1
  norm_num
  ring

theorem cellPrice_factor (k : Fin 310) (j n : ℕ) (hn : bnc k j = n) :
    piX k j = Real.exp (2 * decay * n * logX k (j+1)) := by
  simp only [piX, cellPi, logX, hn]

end Sarkozy.RecordInduction.ChargeIntervals.Fixed
