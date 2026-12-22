module

public import Supplement.PhysicalUpperLineSignedChanges
public import Supplement.PhysicalUpperLineDenseRebates

/-! The actual remaining slack in each band pays a further 1/1000 above
the rebated symmetric or skew leading price. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.DenseRecords.HighTable
open Finset Sarkozy.HsumProof Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.Labellings Sarkozy.UpperComparison
open Sarkozy.RecordInduction.UpperRepair Sarkozy.BlockSpecPaper Sarkozy.ComparisonLawPaper
open Sarkozy.CancellationSteps Sarkozy.MainTarget Sarkozy.BlockAnchor Sarkozy.FirstStagePaper
open Sarkozy.F7Repair Sarkozy.BlockAdapter Sarkozy.SpectralC Sarkozy.Recentering Sarkozy.Extraction

def variant (k : Fin 310) (s : Bool) : Fin 3 := if s then 2 else leVariant k
private def share (k : Fin 310) (s sk : Bool) : ℚ :=
 (if sk then (UpperPrice.stateCap k (LineSwap.state s)).2 else (UpperPrice.stateCap k (LineSwap.state s)).1)/(if s then 2 else 6)

private theorem share_cast (k : Fin 310) (s sk : Bool) : (share k s sk:ℝ)=perRecord k (LineSwap.state s) sk := by
  have c : ∀ s : Bool,(changedOf (LineSwap.state s)).card=if s then 2 else 6 := by decide +kernel
  cases s <;> cases sk <;> simp [share,perRecord,c]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
private theorem slack : ∀ (k : Fin 310) (s sk : Bool),
    let v := variant k s
    0 ≤ DenseMerge.cap v false sk-DenseMerge.rebate v sk+1/1000 ∧
    DenseMerge.cap v false sk-DenseMerge.rebate v sk+1/1000 ≤ share k s sk := by decide +kernel

theorem scalar (b : UpperPrice.UpperBlock) (s sk : Bool) (i) :
    let v := variant b.1 s
    rp (primes b.2.val i)*((DenseMerge.cap v false sk:ℝ)-(DenseMerge.rebate v sk:ℝ)+1/1000)≤price b s sk := by
  let v := variant b.1 s
  let c := (DenseMerge.cap v false sk:ℝ)-(DenseMerge.rebate v sk:ℝ)+1/1000
  have h : 0≤c ∧ c≤(share b.1 s sk:ℝ) := by
    have q := slack b.1 s sk
    dsimp only at q
    have hq : (0:ℝ)≤((DenseMerge.cap v false sk-DenseMerge.rebate v sk+1/1000:ℚ):ℝ) ∧
        ((DenseMerge.cap v false sk-DenseMerge.rebate v sk+1/1000:ℚ):ℝ)≤(share b.1 s sk:ℝ) := by exact_mod_cast q
    simpa only [c,Rat.cast_add,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_sub] using hq
  rw [share_cast] at h
  have sc : rp (primes b.2.val i)≤BlockSpecPaper.blockScale b.2.val := by
    rw [BlockSpecPaper.blockScale,rpow_neg_half_eq]
    exact inv_le_inv₀ (Real.sqrt_pos.mpr (by exact_mod_cast (Fact.out : (primes b.2.val i).Prime).pos))
      (Real.sqrt_pos.mpr (blockLeast_pos _)) |>.mpr (Real.sqrt_le_sqrt (by exact_mod_cast blockLeast_le b.2.val i))
  exact (mul_le_mul sc h.2 h.1 (blockScale_pos _).le).trans_eq (mul_comm _ _)

end Sarkozy.RecordInduction.Selected.Repair.DenseRecords.HighTable
