module

public import Supplement.FarBandData
public import Supplement.FarBandSoundRun

/-! Each checked far-band block encloses the paper's real chord sum on the
original geometric grid, including its first boundary contribution. -/

@[expose] public section

open Finset

namespace Sarkozy.RecordInduction.ChargeIntervals.Fixed

open Sarkozy.NumericalFields Sarkozy.HsumProof

theorem farBlock_fits {k : Fin 310} (hk : 301 ≤ k.val) {prevN n d start len : ℕ}
    (hd : 2 ≤ d) (hn : ∀ i < len, bnc k (start+i) = n)
    (hp : start ≠ 0 → bnc k (start-1) = prevN) :
    Fits (farBlock (farB k) prevN n d start len)
      (∑ i ∈ range len, UpperPrice.chordCell decay d k (start+i)) :=
  farBlock_fits_of_log (far_log k hk) (far_width k hk) hd hn hp

end Sarkozy.RecordInduction.ChargeIntervals.Fixed
