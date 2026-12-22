module
public import Supplement.PhysicalUpperLineDenseHighTable
import all Supplement.PhysicalUpperLineDenseHighTable

/-! Seven exact LR slack thresholds follow the actual price and prime band. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.DenseRecords.LRTier
open Finset Sarkozy.HsumProof Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.Labellings Sarkozy.UpperComparison
open Sarkozy.RecordInduction.UpperRepair Sarkozy.BlockSpecPaper Sarkozy.ComparisonLawPaper
open Sarkozy.CancellationSteps Sarkozy.MainTarget Sarkozy.BlockAnchor Sarkozy.FirstStagePaper
open Sarkozy.F7Repair Sarkozy.BlockAdapter Sarkozy.SpectralC Sarkozy.Recentering Sarkozy.Extraction
open HighTable

inductive Tier | base | pow48 | pow49 | pow50 | pow52 | pow56 | pow60 deriving DecidableEq, Repr

def tier (k : Fin 310) : Tier :=
  if k.val<45 then .base else if k.val<109 then .pow48 else if k.val<173 then .pow49 else
  if k.val<301 then .pow50 else if k.val<305 then .pow52 else if k.val<308 then .pow56 else .pow60

def denom : Tier → ℕ
  | .base=>13500000 | .pow48=>16777216 | .pow49=>23700000 | .pow50=>33554432
  | .pow52=>67108864 | .pow56=>268435456 | .pow60=>1073741824

def cutoff (t : Tier) : ℕ := (denom t)^2

def residual : Tier → ℚ
  | .base=>126/1000 | .pow48=>101/1000 | .pow49=>715/10000 | .pow50=>101/2000
  | .pow52=>253/10000 | .pow56=>79/12500 | .pow60=>79/50000

def allowance : Tier → ℚ
  | .base=>127/1000 | .pow48=>102/1000 | .pow49=>72/1000 | .pow50=>51/1000
  | .pow52=>13/500 | .pow56=>13/2000 | .pow60=>33/20000

def chart : Tier → ℚ
  | .base=>100014/100000 | .pow48=>100011/100000 | .pow49=>100008/100000
  | .pow50=>50003/50000 | .pow52=>100003/100000 | .pow56=>100001/100000 | .pow60=>100001/100000

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
private theorem slack : ∀ (k : Fin 310) (sk : Bool),
    let v:=HighTable.variant k false
    0≤DenseMerge.cap v false sk-DenseMerge.rebate v sk+allowance (tier k) ∧
      DenseMerge.cap v false sk-DenseMerge.rebate v sk+allowance (tier k)≤HighTable.share k false sk := by decide +kernel

set_option maxRecDepth 10000 in
private theorem band : ∀ k : Fin 310, cutoff (tier k)≤(bandOf k).1 := by decide +kernel

theorem eligible (b : UpperPrice.UpperBlock) (i) : cutoff (tier b.1)≤primes b.2.val i := by
  have site:= (mem_filter.mp b.2.2).2
  exact (band b.1).trans (blockPrimes_mem_band site i).1

theorem scalar (b : UpperPrice.UpperBlock) (sk : Bool) (i) :
    let v:=HighTable.variant b.1 false
    rp (primes b.2.val i)*((DenseMerge.cap v false sk:ℝ)-(DenseMerge.rebate v sk:ℝ)+(allowance (tier b.1):ℝ))≤price b false sk := by
  let v:=HighTable.variant b.1 false
  let c:=(DenseMerge.cap v false sk:ℝ)-(DenseMerge.rebate v sk:ℝ)+(allowance (tier b.1):ℝ)
  have h : 0≤c ∧ c≤(HighTable.share b.1 false sk:ℝ) := by
    have q:=slack b.1 sk
    dsimp only at q
    have hq : (0:ℝ)≤((DenseMerge.cap v false sk-DenseMerge.rebate v sk+allowance (tier b.1):ℚ):ℝ) ∧
        ((DenseMerge.cap v false sk-DenseMerge.rebate v sk+allowance (tier b.1):ℚ):ℝ)≤(HighTable.share b.1 false sk:ℝ) := by exact_mod_cast q
    simpa only [c,Rat.cast_add,Rat.cast_sub] using hq
  rw [HighTable.share_cast] at h
  have sc : rp (primes b.2.val i)≤BlockSpecPaper.blockScale b.2.val := by
    rw [BlockSpecPaper.blockScale,rpow_neg_half_eq]
    exact inv_le_inv₀ (Real.sqrt_pos.mpr (by exact_mod_cast (Fact.out : (primes b.2.val i).Prime).pos))
      (Real.sqrt_pos.mpr (blockLeast_pos _)) |>.mpr (Real.sqrt_le_sqrt (by exact_mod_cast blockLeast_le b.2.val i))
  exact (mul_le_mul sc h.2 h.1 (blockScale_pos _).le).trans_eq (mul_comm _ _)

end Sarkozy.RecordInduction.Selected.Repair.DenseRecords.LRTier
