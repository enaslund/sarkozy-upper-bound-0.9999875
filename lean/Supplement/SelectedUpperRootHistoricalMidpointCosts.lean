module

public import Supplement.SelectedUpperRootHistoricalMidpointOperators
import all Supplement.SelectedUpperRootHistoricalBandData

/-! Integer majorants for the two geometric midpoints and their common anchor.
Both adjacent prices come from the same accepted physical class family. -/
@[expose] public section
namespace Sarkozy.HistoricalHigh.Midpoint
open Finset F3Kernel ExtractionK HistoricalForest Supplement.AnchorPrice
open LowInterpolation

inductive Stage | s53 | s54 | s55 deriving DecidableEq

def floor : Stage → ℕ | .s53 => 2^53 | .s54 => 2^54 | .s55 => 2^55

def book (c : Cut) (i : Stage) : Vector ℕ 3 := match c,i with
  | .ll20,.s53 => #v[7703989471, 657123127582998676, 136857832391819645226173]
  | .ll20,.s54 => #v[7682489659, 615522038517225074, 127505978121755685955460]
  | .ll20,.s55 => #v[7670693470, 593346208039640286, 122457735401743155698205]
  | .ll22,.s53 => #v[4868213774, 647198431359205297, 216782621038794893044208]
  | .ll22,.s54 => #v[4854693619, 615774585334042758, 205558151543730596883490]
  | .ll22,.s55 => #v[4847385736, 598698894677304378, 199405364580280387622072]

def val (c : Cut) (i : Stage) (k : ℕ) : ℕ := (book c i).toArray[k-2]?.getD 0

private def lo (c : Cut) (i : Stage) (k : ℕ) : ℚ := match i with
  | .s53 => cap c 18 k | _ => upper c 1 k

private def hi (c : Cut) (i : Stage) (k : ℕ) : ℚ := match i with
  | .s55 => upper c 2 k | _ => upper c 1 k

set_option maxRecDepth 80000 in
private theorem scalar (c : Cut) (i : Stage) (k : ℕ) (hk : k ∈ ({2,3,4}:Finset ℕ)) :
    lo c i k*hi c i k≤(val c i k:ℚ)^2 := by
  have hh : k=2 ∨ k=3 ∨ k=4 := by simpa using hk
  rcases hh with rfl|rfl|rfl <;> cases c <;> cases i <;> decide +kernel

private theorem midpoint_ck {c : Cut} {cs : List CertificateChunk} (h : ChunksAccepted (constants c) 0 cs)
    (full : FullCoverage c cs) (k : ℕ) {L U : ℝ} {a b : ℚ} (hL : 0<L) (hU : U=4*L) (eh : gpEhat c.graph L 36 < 1)
    (lp : ck c cs k L ≤ (a:ℝ)) (up : ck c cs k U ≤ (b:ℝ)) (ha : 0≤a) (_hb : 0≤b)
    (n : ℕ) (hn : a*b ≤ (n:ℚ)^2) : ck c cs k (2*L) ≤ n := by
  let G := constants c
  let os := chunksOutputs G 0 cs
  let P := outputsFamily os
  let recs := outputRecordFunction G os
  have ht : G.WellFormedT := by cases c; exacts [LL20_wellFormedT,LL22_wellFormedT]
  have hc : G.Coherent := by cases c; exacts [LL20_coherent,LL22_coherent]
  have htab : ValidComponentTables G := by cases c; exacts [LL20_validComponentTables,LL22_validComponentTables]
  have hv := (checked_partition_data ht hc htab h (family_of_coverage c h full)).2.1
  have hlog : (1/2:ℝ) = Real.log ((2*L)/L)/Real.log (U/L) := by
    rw [hU]
    field_simp [hL.ne']
    have hh : Real.log 4 = 2*Real.log 2 := by
      rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]; norm_num
    rw [hh]
  have hconv := gp_logconvex_coefficients_leaf c.graph c.sign 36 (decT G.ET) P recs hv k hL
    (show L<U by linarith) (show L≤2*L by linarith) (show 2*L≤U by linarith) hlog eh lp up
  refine (hconv.1.trans hconv.2).trans ?_
  rw [show (1:ℝ)-1/2=1/2 by norm_num,←Real.sqrt_eq_rpow,←Real.sqrt_eq_rpow,←Real.sqrt_mul (by exact_mod_cast ha)]
  exact Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg n,by exact_mod_cast hn⟩

theorem priced {c : Cut} {cs : List CertificateChunk} (i : Stage) (h : ChunksAccepted (constants c) 0 cs)
    (full : FullCoverage c cs) (low : TotalsWithin c (chunksOutputs (constants c) 0 cs))
    (high : ∀ j, Within c j (chunksOutputs (constants c) 0 cs)) (k : ℕ) (hk : k ∈ ({2,3,4}:Finset ℕ)) :
    ck c cs k (floor i) ≤ val c i k := by
  have ha0 (j) : 0≤cap c j k := by unfold cap; positivity
  have hl : point 18=(2:ℝ)^52 := by rw [Band.point_eq,show Band.anchorN 18=2^52 by decide +kernel]; norm_num
  have hh (i : Fin 5) := high_ck i h (high i) k hk
  cases i with
  | s53 =>
    have hleft := low_ck 18 h low k hk
    rw [hl] at hleft
    have he := anchor_ehat c 18
    rw [show (↑(UpperCapsPaper.ll20Row 18).1:ℝ)=point 18 from rfl,hl] at he
    have hx := midpoint_ck h full k (L:=(2:ℝ)^52) (U:=anchor 1) (a:=lo c .s53 k) (b:=hi c .s53 k) (by norm_num)
      (by norm_num [anchor,rootSize]) he hleft (by simpa only [hi,Rat.cast_natCast] using hh 1) (ha0 18) (Nat.cast_nonneg _)
      _ (scalar c .s53 k hk)
    simpa only [floor,Nat.cast_pow,Nat.cast_ofNat,show 2*(2:ℝ)^52=2^53 by norm_num] using hx
  | s54 =>
    have hx := hh 1
    have hg : upper c 1 k = val c .s54 k := by
      have hks : k=2 ∨ k=3 ∨ k=4 := by simpa using hk
      rcases hks with rfl|rfl|rfl <;> cases c <;> decide +kernel
    rw [hg] at hx
    exact hx
  | s55 =>
    have hx := midpoint_ck h full k (L:=(anchor 1:ℝ)) (U:=anchor 2) (a:=lo c .s55 k) (b:=hi c .s55 k)
      (anchor_pos 1) (by norm_num [anchor,rootSize]) (ehat c 1)
      (by simpa only [lo,Rat.cast_natCast] using hh 1) (by simpa only [hi,Rat.cast_natCast] using hh 2)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) _ (scalar c .s55 k hk)
    convert hx using 2
    norm_num [floor,anchor,rootSize]

end Sarkozy.HistoricalHigh.Midpoint
