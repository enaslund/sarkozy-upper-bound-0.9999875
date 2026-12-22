module

public import Supplement.SelectedUpperRootHistoricalPivot
public import Supplement.SelectedUpperRootHistoricalGap
public import Supplement.SelectedUpperRootHistoricalCollision56
public import Supplement.SelectedUpperRootHistoricalMean

/-! Reuse the historical nonstar books and the physical 36-site signed
pivots at all nine high-grid starts from 2^52 through 2^64. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.RootFrame.HistoricalGrid

open Finset Sarkozy.SecondOrder Sarkozy.UpperCapsPaper.StarPivot Sarkozy.SpectralD.Root
  Sarkozy.Spectral Sarkozy.Labellings Sarkozy.InfluenceGlue Sarkozy.SpectralD Sarkozy.SpectralC
open scoped InnerProductSpace

def histCut : Cut → Sarkozy.Supplement.AnchorPrice.Cut | .chamber => .ll20 | .layer => .ll22

/-- One finite remaining span pays all 19 low and all five high grids. -/
def Paid (c : Cut) : Prop := ∃ mid low high,
  Sarkozy.HistoricalHigh.Span (histCut c) (Sarkozy.HistoricalHigh.headEnd (histCut c)) mid
      (Sarkozy.HistoricalHigh.gapMass (histCut c)) low high ∧
    mid ≤ Sarkozy.HistoricalFull.FourColumns.startKey ∧
    (∀ j i b, low j i b ≤ Sarkozy.HistoricalHigh.lowRoom (histCut c) j i b) ∧
    (∀ j i b, high j i b ≤ Sarkozy.HistoricalHigh.highRoom (histCut c) j i b)

inductive Stage | s52 | s53 | s54 | s55 | s56 | s57 | s58 | s60 | s64 deriving DecidableEq

def bits : Stage → ℕ | .s52 => 52 | .s53 => 53 | .s54 => 54 | .s55 => 55 | .s56 => 56 | .s57 => 57 | .s58 => 58 | .s60 => 60 | .s64 => 64
def floor (s : Stage) : ℕ := 2^(bits s)
def scale (s : Stage) : ℕ := Nat.sqrt (floor s)
def anchorIndex : Stage → Fin 5 | .s52 | .s53 => 0 | .s54 | .s55 => 1 | .s56 | .s57 => 2 | .s58 => 3 | .s60 | .s64 => 4

def marginal : Cut → Stage → ℚ
  | .chamber,.s52 => 140098/100
  | .chamber,.s53 => 119170/100
  | .chamber,.s54 => 102044/100
  | .chamber,.s55 => 88103/100
  | .layer,.s52 => 53309/100
  | .layer,.s53 => 45728/100
  | .layer,.s54 => 39624/100
  | .layer,.s55 => 34746/100
  | .chamber,.s56 => 7684/10 | .chamber,.s57 => 6782/10 | .chamber,.s58 => 6068/10
  | .chamber,.s60 => 5081/10 | .chamber,.s64 => 420
  | .layer,.s56 => 309 | .layer,.s57 => 279 | .layer,.s58 => 2554/10 | .layer,.s60 => 225 | .layer,.s64 => 199

def R : Cut → Stage → ℚ
  | .chamber,.s52 => 27626/100
  | .chamber,.s53 => 16234/100
  | .chamber,.s54 => 9248/100
  | .chamber,.s55 => 5830/100
  | .layer,.s52 => 22872/100
  | .layer,.s53 => 12974/100
  | .layer,.s54 => 7146/100
  | .layer,.s55 => 4342/100
  | .chamber,.s56 => 374/10 | .chamber,.s57 => 248/10 | .chamber,.s58 => 167/10
  | .chamber,.s60 => 8 | .chamber,.s64 => 2
  | .layer,.s56 => 271/10 | .layer,.s57 => 175/10 | .layer,.s58 => 115/10 | .layer,.s60 => 6 | .layer,.s64 => 2

def mixed : Cut → Stage → ℚ
  | .chamber,.s52 => 167727/100
  | .chamber,.s53 => 135407/100
  | .chamber,.s54 => 111295/100
  | .chamber,.s55 => 93935/100
  | .layer,.s52 => 76200/100
  | .layer,.s53 => 58800/100
  | .layer,.s54 => 46800/100
  | .layer,.s55 => 39100/100
  | .chamber,.s56 => 806 | .chamber,.s57 => 7031/10 | .chamber,.s58 => 624
  | .chamber,.s60 => 517 | .chamber,.s64 => 423
  | .layer,.s56 => 337 | .layer,.s57 => 297 | .layer,.s58 => 268 | .layer,.s60 => 232 | .layer,.s64 => 202

def lower : Cut → Stage → ℕ
  | .chamber,.s52 => 374
  | .chamber,.s53 => 259
  | .chamber,.s54 => 189
  | .chamber,.s55 => 154
  | .layer,.s52 => 266
  | .layer,.s53 => 166
  | .layer,.s54 => 108
  | .layer,.s55 => 80
  | .chamber,.s56 => 134 | .chamber,.s57 => 122 | .chamber,.s58 => 113 | .chamber,.s60 => 105 | .chamber,.s64 => 98
  | .layer,.s56 => 63 | .layer,.s57 => 54 | .layer,.s58 => 48 | .layer,.s60 => 42 | .layer,.s64 => 38

def upper : Cut → Stage → ℕ
  | .chamber,.s52 => 2813263
  | .chamber,.s53 => 1833524
  | .chamber,.s54 => 1238671
  | .chamber,.s55 => 882388
  | .layer,.s52 => 580650
  | .layer,.s53 => 345748
  | .layer,.s54 => 219027
  | .layer,.s55 => 152883
  | .chamber,.s56 => 650000 | .chamber,.s57 => 495000 | .chamber,.s58 => 390000
  | .chamber,.s60 => 267600 | .chamber,.s64 => 179200
  | .layer,.s56 => 114000 | .layer,.s57 => 89000 | .layer,.s58 => 72000 | .layer,.s60 => 54000 | .layer,.s64 => 41000

theorem floor52 (s : Stage) : 2^52 ≤ floor s := by cases s <;> decide +kernel

theorem R_nonneg (c : Cut) (s : Stage) : 0 ≤ (R c s:ℝ) := by cases c <;> cases s <;> norm_num [R]

theorem mixed_nonneg (c : Cut) (s : Stage) : 0 ≤ (mixed c s:ℝ) := by cases c <;> cases s <;> norm_num [mixed]

theorem rate (late : Stage) {p : ℕ} (hp : floor late ≤ p) : rp p ≤ (scale late:ℝ)⁻¹ := by
  have hf : (0:ℝ)<scale late := by exact_mod_cast (show 0 < scale late by cases late <;> decide +kernel)
  have hs : (scale late:ℝ)≤Real.sqrt p := by
    apply (Real.le_sqrt (by positivity) (Nat.cast_nonneg _)).mpr
    exact_mod_cast (show scale late ^ 2 ≤ p by rw [pow_two]; exact (Nat.sqrt_le (floor late)).trans hp)
  exact inv_anti₀ hf hs

set_option maxHeartbeats 2600000 in
private theorem norm20 (late : Stage) {p : ℕ} [Fact p.Prime] (hp : floor late ≤ p)
    (hp3 : p%4=3) (W : Target.Weil) (M : Target.MovingRoot)
    (hne : (injLabellings (ZMod p) SpectralD.Root.LL20.G).Nonempty) :
    let H := l2Map (SpectralD.Root.LL20.halfLaw hne) (star .chamber p)
    let e := cutOne SpectralD.Root.LL20 hne
    ‖H-⟪e,H⟫_ℝ • e‖ ≤ rp p*(marginal .chamber late:ℝ) := by
  let _ := LL20_normLinear
  let code := (fun (v : SpectralD.Root.LL20.cut.Half) => slotCode v.1)
  let w := vertexRow code LL20_normOrder LL20_normRows
  have hg := group_at_vertex LL20_sigTable LL20_normOrder LL20_normRows
    LL20_vertex code LL20_mask (starCoeff SpectralD.Root.LL20.Nset (starCoef (p:=p) SpectralD.Root.LL20)) LL20_norm_prefixes
    (by decide +kernel) LL20_normRows_agree (LL20_supportCoeff hp3)
  let q := (scale late:ℚ)⁻¹
  have hq : 1/Real.sqrt p ≤ (q:ℝ) := by simpa [q,rp] using rate late hp
  have h := Pivot.centered_current SpectralD.Root.LL20 (show firstBand ≤ p from (show firstBand ≤ 2^52 by decide +kernel).trans ((floor52 late).trans hp))
    q hq W M hne w LL20_card_half (fun v => (LL20_degree v).trans (hg v).1.symm)
    (by decide +kernel) (by cases late <;> decide +kernel) (fun v => (hg v).2)
  have htest : Pivot.currentSquare q w ≤ (marginal .chamber late:ℚ)^2 := by cases late <;> decide +kernel
  have hroot : Real.sqrt (Pivot.currentSquare q w:ℝ) ≤ (marginal .chamber late:ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by cases late <;> norm_num [marginal],by exact_mod_cast htest⟩
  have hh := h.trans (mul_le_mul_of_nonneg_left hroot (by positivity : (0:ℝ) ≤ 1/Real.sqrt p))
  simp only [rp,one_div,star,physical] at hh ⊢
  convert hh using 1
  congr! 12

set_option maxHeartbeats 2600000 in
private theorem norm22 (late : Stage) {p : ℕ} [Fact p.Prime] (hp : floor late ≤ p)
    (hp3 : p%4=3) (W : Target.Weil) (M : Target.MovingRoot)
    (hne : (injLabellings (ZMod p) SpectralD.Root.LL22.G).Nonempty) :
    let H := l2Map (SpectralD.Root.LL22.halfLaw hne) (star .layer p)
    let e := cutOne SpectralD.Root.LL22 hne
    ‖H-⟪e,H⟫_ℝ • e‖ ≤ rp p*(marginal .layer late:ℝ) := by
  let _ := LL22_normLinear
  let code := (fun (v : SpectralD.Root.LL22.cut.Half) => slotCode v.1 / 2)
  let w := vertexRow code LL22_normOrder LL22_normRows
  have hg := group_at_vertex LL22_sigTable LL22_normOrder LL22_normRows
    LL22_vertex code LL22_mask (starCoeff SpectralD.Root.LL22.Nset (starCoef (p:=p) SpectralD.Root.LL22)) LL22_norm_prefixes
    (by decide +kernel) LL22_normRows_agree (LL22_supportCoeff hp3)
  let q := (scale late:ℚ)⁻¹
  have hq : 1/Real.sqrt p ≤ (q:ℝ) := by simpa [q,rp] using rate late hp
  have h := Pivot.centered_current SpectralD.Root.LL22 (show firstBand ≤ p from (show firstBand ≤ 2^52 by decide +kernel).trans ((floor52 late).trans hp))
    q hq W M hne w LL22_card_half (fun v => (LL22_degree v).trans (hg v).1.symm)
    (by decide +kernel) (by cases late <;> decide +kernel) (fun v => (hg v).2)
  have htest : Pivot.currentSquare q w ≤ (marginal .layer late:ℚ)^2 := by cases late <;> decide +kernel
  have hroot : Real.sqrt (Pivot.currentSquare q w:ℝ) ≤ (marginal .layer late:ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by cases late <;> norm_num [marginal],by exact_mod_cast htest⟩
  have hh := h.trans (mul_le_mul_of_nonneg_left hroot (by positivity : (0:ℝ) ≤ 1/Real.sqrt p))
  simp only [rp,one_div,star,physical] at hh ⊢
  convert hh using 1
  congr! 12

theorem centered_star (c : Cut) (late : Stage) {p : ℕ} [Fact p.Prime] (hp : floor late ≤ p)
    (hp3 : p%4=3) (W : Target.Weil) (M : Target.MovingRoot)
    (hne : (injLabellings (ZMod p) (physical c).G).Nonempty) :
    let H := l2Map ((physical c).halfLaw hne) (star c p)
    let e := cutOne (physical c) hne
    ‖H-⟪e,H⟫_ℝ • e‖ ≤ rp p*(marginal c late:ℝ) := by
  cases c with
  | chamber => exact norm20 late hp hp3 W M hne
  | layer => exact norm22 late hp hp3 W M hne

end Sarkozy.RecordInduction.UpperPrime.RootFrame.HistoricalGrid
