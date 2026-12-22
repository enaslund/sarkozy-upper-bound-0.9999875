module

public import Supplement.SelectedUpperRootHistoricalLowData

/-! The centered star norm on all 301 LL20 bands uses the physical signed
pivot groups, in exactly the order validated in Certificate 27.9. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.RootFrame.LowChamber

open Finset Sarkozy.SecondOrder Sarkozy.UpperCapsPaper.StarPivot Sarkozy.SpectralD.Root
  Sarkozy.Spectral Sarkozy.Labellings Sarkozy.InfluenceGlue Sarkozy.SpectralD Sarkozy.SpectralC
open Sarkozy.HistoricalHigh.LowInterpolation
open scoped InnerProductSpace

theorem currentD_sq (q : ℚ) (w : Sarkozy.UpperCapsPaper.StarPivot.Row) :
    Pivot.secondCap q w ≤ (Pivot.currentD q w)^2 := by
  let x := ((2:ℚ)^20*Pivot.secondCap q w)
  let n := x.ceil.toNat
  have h1 : x ≤ (n:ℚ) := by
    apply Rat.le_ceil.trans
    exact_mod_cast Int.self_le_toNat x.ceil
  have h2 : n ≤ (Nat.sqrt n+1)^2 := (Nat.sqrt_lt'.mp (Nat.lt_succ_self _)).le
  have h3 : (n:ℚ) ≤ ((Nat.sqrt n:ℚ)+1)^2 := by exact_mod_cast h2
  unfold Pivot.currentD
  change Pivot.secondCap q w ≤ ((↑(Nat.sqrt n+1):ℚ)/(2^10))^2
  push_cast
  dsimp only [x] at h1
  linarith only [h1,h3]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem centered (b : Fin 301) {p : ℕ} [Fact p.Prime] (hp : Band.start b ≤ p)
    (hp3 : p%4=3) (W : Target.Weil) (M : Target.MovingRoot)
    (hne : (injLabellings (ZMod p) SpectralD.Root.LL20.G).Nonempty) :
    let H := l2Map (SpectralD.Root.LL20.halfLaw hne) (star .chamber p)
    let e := cutOne SpectralD.Root.LL20 hne
    ‖H-⟪e,H⟫_ℝ • e‖ ≤ rp p*(marginal b:ℝ) := by
  let _ := LL20_normLinear
  let code := (fun (v : SpectralD.Root.LL20.cut.Half) => slotCode v.1)
  let w := vertexRow code LL20_normOrder LL20_normRows
  have hg := group_at_vertex LL20_sigTable LL20_normOrder LL20_normRows
    LL20_vertex code LL20_mask (starCoeff SpectralD.Root.LL20.Nset (starCoef (p:=p) SpectralD.Root.LL20)) LL20_norm_prefixes
    (by decide +kernel) LL20_normRows_agree (LL20_supportCoeff hp3)
  have hq : 1/Real.sqrt p ≤ (q b:ℝ) := by simpa only [one_div,rp] using rate b hp
  have h := Pivot.centered_current SpectralD.Root.LL20 ((floor b).trans hp)
    (q b) hq W M hne w LL20_card_half (fun v => (LL20_degree v).trans (hg v).1.symm)
    (by decide +kernel) (fun v => currentD_sq _ _) (fun v => (hg v).2)
  have htest : ∀ i : Fin 301, Pivot.currentSquare (q i) w ≤ (marginal i)^2 := by decide +kernel
  have hroot := Real.sqrt_le_iff.mpr ⟨marginal_nonneg b,show (Pivot.currentSquare (q b) w:ℝ) ≤ (marginal b:ℝ)^2 by exact_mod_cast htest b⟩
  have hh := h.trans (mul_le_mul_of_nonneg_left hroot (by positivity : (0:ℝ) ≤ 1/Real.sqrt p))
  simp only [rp,one_div,star,physical] at hh ⊢
  convert hh using 1
  congr! 12

end Sarkozy.RecordInduction.UpperPrime.RootFrame.LowChamber
