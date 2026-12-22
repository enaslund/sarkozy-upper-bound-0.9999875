module

public import Supplement.FarBandCharges

/-! Prime distribution used by the upper-band charges. Only residue three
and points inside the actual bands enter partial summation. -/

@[expose] public section

namespace Sarkozy.RecordInduction.UpperPrice

open Finset Sarkozy.PartV Sarkozy.NumericalFields Sarkozy.HsumProof Sarkozy.Misc
  Sarkozy.PartVLaws Sarkozy.MainTarget Sarkozy.BlockSpecPaper Sarkozy.UpperComparison

/-- On each published upper band, use the log of its left endpoint throughout. -/
def BandPrimeCounts : Prop :=
  ∀ (k : Fin 310) (t : ℝ), (bandOf k).1 ≤ t → t ≤ (bandOf k).2 →
    |Target.theta4 t 3 - t/2| ≤ 2411 / (5000000 * Real.log (bandOf k).1) * t

theorem BandPrimeCounts.of_bmor (H : Target.BMOR) : BandPrimeCounts :=
  fun k _ h _ => bmor_eta_le H (bandX_pos k) h

theorem BandPrimeCounts.charges (H : BandPrimeCounts) : ChargeBounds := by
  intro k d hd
  have hcells : ∑ j ∈ range (bandN k), cellCharge (cellPsB k j) (bnc k j) decay ((d:ℝ)/2) =
      ∑ j ∈ range (bandN k), cellCharge (cellList (bx k j) (bx k (j+1))) (bnc k j) decay ((d:ℝ)/2) := by
    obtain ⟨-, hbot, htop⟩ := rule_eq k
    unfold cellPsB
    rw [hbot, htop]
  have hx : (1:ℝ) < (bandOf k).1 := by linarith [bandX_pos k]
  have h0 : bx k 0 = ((bandOf k).1:ℝ) := cellPoint_zero _ _ _
  have hn : bx k (bandN k) = ((bandOf k).2:ℝ) := cellPoint_self (one_le_bandN k)
  have hcharge := cell_charge (one_le_bandN k) (bx k) (by rwa [h0])
    (fun j _ => cellPoint_mono (by linarith : (0:ℝ) < (bandOf k).1) (bandXY k).le _ _)
    (fun j hj => notPrime3_cellPoint (band_even k).1 (band_even k).2 (one_le_bandN k) hj)
    (bnc k) (fun j hj => one_le_bnc k hj) (by norm_num [decay] : 0 ≤ decay)
    (show 0 ≤ (d:ℝ)/2 by positivity)
    (e := 2411 / (5000000 * Real.log (bx k 0)))
    (fun t ht ht' => by rw [h0] at ht ⊢; rw [hn] at ht'; exact H k t ht ht')
  have hb := (bandCells_le k (by norm_num [decay] : 0 ≤ decay) d).trans
    (hcells.le.trans (show _ ≤ bandBound decay d k from hcharge))
  unfold blocks selection
  simpa only [mul_comm] using hb.trans ((bandBound_le_chordCells decay (mem_Icc.mp hd).1 k).trans
    (ChargeIntervals.verified_enclosures k d hd))

end Sarkozy.RecordInduction.UpperPrice
