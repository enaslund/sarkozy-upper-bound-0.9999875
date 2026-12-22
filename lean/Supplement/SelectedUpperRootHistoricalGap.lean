module

public import Supplement.SelectedUpperRootHistoricalHeadData20
public import Supplement.SelectedUpperRootHistoricalHeadData22
public import Supplement.HistoricalHead.LL20NextSixteen
public import Supplement.HistoricalHead.LL22NextSixteen

/-! The first 96 historical root classes and the terminal four columns are
kernel-verified. An ordered span in between pays only the remaining mass
and fixed-point allowances, on both the 19 low and the five high grids. -/
@[expose] public section
namespace Sarkozy.HistoricalHigh

open F3Kernel HistoricalFull HistoricalAssembly HistoricalForest Labellings SpectralD UpperCapsPaper
open Supplement.AnchorPrice Supplement.PartitionData HistoricalFull.FourColumns

def headEnd : Cut → ℕ | .ll20 => 50855937 | .ll22 => 50880513

/-- The exact number of edge masks in the first 96 ordered cylinders. -/
def headMass : Cut → ℕ
  | .ll20 => 19691383467778197985238084737547357778075738839512394855783729638303464957581735869522705816345073807795695189752833
  | .ll22 => 1174127947723417234475264622088712133254041489142336917783411886463642829877548691431345123032814968660818945

def headLow : Cut → Table
  | .ll20 => add (rowTable LL20FirstEighty.expected) (rowTable LL20NextSixteen.expected)
  | .ll22 => add (rowTable LL22FirstEighty.expected) (rowTable LL22NextSixteen.expected)

def headHigh : Cut → HighTable
  | .ll20 => fun j i b => highTable LL20FirstEighty.highRows j i b + highTable LL20NextSixteen.highRows j i b
  | .ll22 => fun j i b => highTable LL22FirstEighty.highRows j i b + highTable LL22NextSixteen.highRows j i b

theorem head (c : Cut) : Span c 0 (headEnd c) (headMass c) (headLow c) (headHigh c) := by
  cases c
  · exact LL20FirstEighty.checked_span.join LL20NextSixteen.checked_span
  · exact LL22FirstEighty.checked_span.join LL22NextSixteen.checked_span

/-- The checked prefix alone covers more than 49.97% of all masks on
LL20 and more than 49.99% on LL22. The charges are checked separately. -/
theorem head_coverage :
    4997*2^384 < 10000*headMass .ll20 ∧ 4999*2^360 < 10000*headMass .ll22 := by
  decide +kernel

def gapMass (c : Cut) : ℕ := remainingMass c - headMass c

noncomputable def lowRoom (c : Cut) (j : Fin 19) (i : Fin 3) (b : Bool) : ℕ :=
  residual c (suffix c) j i b - headLow c j i b

noncomputable def highRoom (c : Cut) (j : Fin 5) (i : Fin 3) (b : Bool) : ℕ :=
  remaining c j i b - headHigh c j i b

set_option maxRecDepth 20000 in
private theorem mass_sum (c : Cut) : headMass c+gapMass c=remainingMass c := by
  have h : headMass c ≤ remainingMass c := by
    cases c
    · exact (by decide +kernel : headMass .ll20 ≤ 2^384-4398046650926).trans_eq LL20_remainingMass.symm
    · exact (by decide +kernel : headMass .ll22 ≤ 2^360-1099511696963).trans_eq LL22_remainingMass.symm
  unfold gapMass
  omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem head_within (c : Cut) :
    (∀ j i b, headLow c j i b ≤ residual c (suffix c) j i b) ∧
    (∀ j i b, headHigh c j i b ≤ remaining c j i b) := by
  cases c <;> decide +kernel

theorem prefix_of_gap {c : Cut} {mid : ℕ} {low : Table} {high : HighTable}
    (gap : Span c (headEnd c) mid (gapMass c) low high) :
    Span c 0 mid (remainingMass c) (add (headLow c) low) (fun j i b => headHigh c j i b+high j i b) := by
  have h := (head c).join gap
  rwa [mass_sum] at h

theorem low_of_gap {c : Cut} {mid : ℕ} {low : Table} {high : HighTable}
    (gap : Span c (headEnd c) mid (gapMass c) low high) (ordered : mid ≤ startKey)
    (paid : ∀ j i b, low j i b ≤ lowRoom c j i b) :
    ∃ cs, ChunksAccepted (constants c) 0 cs ∧ FullCoverage c cs ∧
      TotalsWithin c (chunksOutputs (constants c) 0 cs) := by
  obtain ⟨cs,v,_⟩ := prefix_of_gap gap
  refine ⟨cs++(suffix c).chunks,full_of_prefix v ordered ?_⟩
  intro j i b
  have h := paid j i b
  have hs := (head_within c).1 j i b
  unfold lowRoom at h
  unfold add
  omega

theorem high_of_gap {c : Cut} {mid : ℕ} {low : Table} {high : HighTable}
    (gap : Span c (headEnd c) mid (gapMass c) low high) (ordered : mid ≤ startKey)
    (j : Fin 5) (paid : ∀ i b, high j i b ≤ highRoom c j i b)
    {p : ℕ} [Fact p.Prime] (w : WeilBound (ZMod p)) (h4 : Extraction.FourCycleBound p)
    (hp : anchor j ≤ p) (hne : (injLabellings (ZMod p) (physical c).G).Nonempty) :
    let D := physical c
    let B := polynomial c j (Real.sqrt p)⁻¹
    ‖LinearMap.toContinuousLinearMap (Cx.nsOp D hne)‖ ≤ B ∧
    ‖LinearMap.toContinuousLinearMap (Cx.kernelOpC (D.halfLaw hne).weight
      (Cx.nsKer (p := p) D))‖ ≤ B := by
  apply (prefix_of_gap gap).high_operator ordered j _ w h4 hp hne
  intro i b
  have h := paid i b
  have hs := (head_within c).2 j i b
  unfold highRoom at h
  omega

end Sarkozy.HistoricalHigh
