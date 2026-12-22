module

public import Supplement.SelectedUpperRootHistoricalLowLayerData
public import Supplement.SelectedUpperRootHistoricalLowPivot

/-! The centered star norm on all 301 LL22 bands uses the physical signed
pivot groups, in exactly the order validated in Certificate 27.9. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.RootFrame.LowLayer

open Finset Sarkozy.SecondOrder Sarkozy.UpperCapsPaper.StarPivot Sarkozy.SpectralD.Root
  Sarkozy.Spectral Sarkozy.Labellings Sarkozy.InfluenceGlue Sarkozy.SpectralD Sarkozy.SpectralC
open Sarkozy.HistoricalHigh.LowInterpolation
open scoped InnerProductSpace

open LowChamber (q rate floor currentD_sq)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem centered (b : Fin 301) {p : ℕ} [Fact p.Prime] (hp : Band.start b ≤ p)
    (hp3 : p%4=3) (W : Target.Weil) (M : Target.MovingRoot)
    (hne : (injLabellings (ZMod p) SpectralD.Root.LL22.G).Nonempty) :
    let H := l2Map (SpectralD.Root.LL22.halfLaw hne) (star .layer p)
    let e := cutOne SpectralD.Root.LL22 hne
    ‖H-⟪e,H⟫_ℝ • e‖ ≤ rp p*(marginal b:ℝ) := by
  let _ := LL22_normLinear
  let code := (fun (v : SpectralD.Root.LL22.cut.Half) => slotCode v.1 / 2)
  let w := vertexRow code LL22_normOrder LL22_normRows
  have hg := group_at_vertex LL22_sigTable LL22_normOrder LL22_normRows
    LL22_vertex code LL22_mask (starCoeff SpectralD.Root.LL22.Nset (starCoef (p:=p) SpectralD.Root.LL22)) LL22_norm_prefixes
    (by decide +kernel) LL22_normRows_agree (LL22_supportCoeff hp3)
  have hq : 1/Real.sqrt p ≤ (q b:ℝ) := by simpa only [one_div,rp] using rate b hp
  have h := Pivot.centered_current SpectralD.Root.LL22 ((floor b).trans hp)
    (q b) hq W M hne w LL22_card_half (fun v => (LL22_degree v).trans (hg v).1.symm)
    (by decide +kernel) (fun v => currentD_sq _ _) (fun v => (hg v).2)
  have htest : ∀ i : Fin 301, Pivot.currentSquare (q i) w ≤ (marginal i)^2 := by decide +kernel
  have hroot := Real.sqrt_le_iff.mpr ⟨marginal_nonneg b,show (Pivot.currentSquare (q b) w:ℝ) ≤ (marginal b:ℝ)^2 by exact_mod_cast htest b⟩
  have hh := h.trans (mul_le_mul_of_nonneg_left hroot (by positivity : (0:ℝ) ≤ 1/Real.sqrt p))
  simp only [rp,one_div,star,physical] at hh ⊢
  convert hh using 1
  congr! 12

end Sarkozy.RecordInduction.UpperPrime.RootFrame.LowLayer
