module
public import Supplement.PhysicalUpperLineDenseHighTable
import all Supplement.PhysicalUpperLineDenseHighTable

/-! Each of the 310 published RL shares pays the certified nonstar and
marginal-repair residual on top of either rebated leading form. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.DenseRecords.LowTable
open Finset Sarkozy.HsumProof Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.Labellings Sarkozy.UpperComparison
open Sarkozy.RecordInduction.UpperRepair Sarkozy.BlockSpecPaper Sarkozy.ComparisonLawPaper
open Sarkozy.CancellationSteps Sarkozy.MainTarget Sarkozy.BlockAnchor Sarkozy.FirstStagePaper
open Sarkozy.F7Repair Sarkozy.BlockAdapter Sarkozy.SpectralC Sarkozy.Recentering Sarkozy.Extraction

open HighTable
set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
private theorem slack : ∀ (k : Fin 310) (sk : Bool),
    let v : Fin 3 := 2
    0 ≤ DenseMerge.cap v false sk-DenseMerge.rebate v sk+9/40 ∧
    DenseMerge.cap v false sk-DenseMerge.rebate v sk+9/40 ≤ share k true sk := by decide +kernel

theorem scalar (b : UpperPrice.UpperBlock) (sk : Bool) (i) :
    let v : Fin 3 := 2
    rp (primes b.2.val i)*((DenseMerge.cap v false sk:ℝ)-(DenseMerge.rebate v sk:ℝ)+9/40)≤price b true sk := by
  let v : Fin 3 := 2
  let c := (DenseMerge.cap v false sk:ℝ)-(DenseMerge.rebate v sk:ℝ)+9/40
  have h : 0≤c ∧ c≤(share b.1 true sk:ℝ) := by
    have q := slack b.1 sk
    dsimp only at q
    have hq : (0:ℝ)≤((DenseMerge.cap v false sk-DenseMerge.rebate v sk+9/40:ℚ):ℝ) ∧
        ((DenseMerge.cap v false sk-DenseMerge.rebate v sk+9/40:ℚ):ℝ)≤(share b.1 true sk:ℝ) := by exact_mod_cast q
    simpa only [c,Rat.cast_add,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_sub,Rat.cast_natCast] using hq
  rw [share_cast] at h
  have sc : rp (primes b.2.val i)≤BlockSpecPaper.blockScale b.2.val := by
    rw [BlockSpecPaper.blockScale,rpow_neg_half_eq]
    exact inv_le_inv₀ (Real.sqrt_pos.mpr (by exact_mod_cast (Fact.out : (primes b.2.val i).Prime).pos))
      (Real.sqrt_pos.mpr (blockLeast_pos _)) |>.mpr (Real.sqrt_le_sqrt (by exact_mod_cast blockLeast_le b.2.val i))
  exact (mul_le_mul sc h.2 h.1 (blockScale_pos _).le).trans_eq (mul_comm _ _)

end Sarkozy.RecordInduction.Selected.Repair.DenseRecords.LowTable
