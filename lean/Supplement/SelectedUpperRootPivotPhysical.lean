module

public import Supplement.SelectedUpperRootPivotNorm

/-! The two signed norm orders of Certificate 27.9 applied on the high-prime
chamber and layer tails. All 36 terms and their prefix sums are evaluated in ℚ. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.RootFrame

open Finset Sarkozy.SecondOrder Sarkozy.UpperCapsPaper.StarPivot Sarkozy.SpectralD.Root
  Sarkozy.Spectral Sarkozy.Labellings Sarkozy.InfluenceGlue Sarkozy.SpectralD Sarkozy.SpectralC
open scoped InnerProductSpace

def marginalPrice : Cut → ℕ | .chamber => 406 | .layer => 195

set_option maxHeartbeats 1600000 in
private theorem norm20 {p : ℕ} [Fact p.Prime] (hp : lowerAnchor .chamber ≤ p)
    (hp3 : p%4=3) (W : Target.Weil) (M : Target.MovingRoot)
    (hne : (injLabellings (ZMod p) SpectralD.Root.LL20.G).Nonempty) :
    let H := l2Map (SpectralD.Root.LL20.halfLaw hne) (star .chamber p)
    let e := cutOne SpectralD.Root.LL20 hne
    ‖H-⟪e,H⟫_ℝ • e‖ ≤ rp p*(marginalPrice .chamber:ℝ) := by
  let _ := LL20_normLinear
  let code := (fun (v : SpectralD.Root.LL20.cut.Half) => slotCode v.1)
  let w := vertexRow code LL20_normOrder LL20_normRows
  have hg := group_at_vertex LL20_sigTable LL20_normOrder LL20_normRows
    LL20_vertex code LL20_mask (starCoeff SpectralD.Root.LL20.Nset (starCoef (p:=p) SpectralD.Root.LL20)) LL20_norm_prefixes
    (by decide +kernel) LL20_normRows_agree (LL20_supportCoeff hp3)
  let q := (lowerScale .chamber:ℚ)⁻¹
  have hq : 1/Real.sqrt p ≤ (q:ℝ) := by simpa [q,rp] using high_rate .chamber hp
  have h := Pivot.centered SpectralD.Root.LL20 (show firstBand ≤ p from (by decide +kernel : firstBand ≤ lowerAnchor .chamber).trans hp)
    q hq W M hne w LL20_card_half (fun v => (LL20_degree v).trans (hg v).1.symm)
    (by decide +kernel) (fun v => (hg v).2)
  have htest : Pivot.squareCap q w ≤ (marginalPrice .chamber:ℚ)^2 := by decide +kernel
  have hroot : Real.sqrt (Pivot.squareCap q w:ℝ) ≤ (marginalPrice .chamber:ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by positivity,by exact_mod_cast htest⟩
  have hh := h.trans (mul_le_mul_of_nonneg_left hroot (by positivity : (0:ℝ) ≤ 1/Real.sqrt p))
  simp only [rp,one_div,star,physical] at hh ⊢
  convert hh using 1
  congr! 12

set_option maxHeartbeats 1600000 in
private theorem norm22 {p : ℕ} [Fact p.Prime] (hp : lowerAnchor .layer ≤ p)
    (hp3 : p%4=3) (W : Target.Weil) (M : Target.MovingRoot)
    (hne : (injLabellings (ZMod p) SpectralD.Root.LL22.G).Nonempty) :
    let H := l2Map (SpectralD.Root.LL22.halfLaw hne) (star .layer p)
    let e := cutOne SpectralD.Root.LL22 hne
    ‖H-⟪e,H⟫_ℝ • e‖ ≤ rp p*(marginalPrice .layer:ℝ) := by
  let _ := LL22_normLinear
  let code := (fun (v : SpectralD.Root.LL22.cut.Half) => slotCode v.1 / 2)
  let w := vertexRow code LL22_normOrder LL22_normRows
  have hg := group_at_vertex LL22_sigTable LL22_normOrder LL22_normRows
    LL22_vertex code LL22_mask (starCoeff SpectralD.Root.LL22.Nset (starCoef (p:=p) SpectralD.Root.LL22)) LL22_norm_prefixes
    (by decide +kernel) LL22_normRows_agree (LL22_supportCoeff hp3)
  let q := (lowerScale .layer:ℚ)⁻¹
  have hq : 1/Real.sqrt p ≤ (q:ℝ) := by simpa [q,rp] using high_rate .layer hp
  have h := Pivot.centered SpectralD.Root.LL22 (show firstBand ≤ p from (by decide +kernel : firstBand ≤ lowerAnchor .layer).trans hp)
    q hq W M hne w LL22_card_half (fun v => (LL22_degree v).trans (hg v).1.symm)
    (by decide +kernel) (fun v => (hg v).2)
  have htest : Pivot.squareCap q w ≤ (marginalPrice .layer:ℚ)^2 := by decide +kernel
  have hroot : Real.sqrt (Pivot.squareCap q w:ℝ) ≤ (marginalPrice .layer:ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by positivity,by exact_mod_cast htest⟩
  have hh := h.trans (mul_le_mul_of_nonneg_left hroot (by positivity : (0:ℝ) ≤ 1/Real.sqrt p))
  simp only [rp,one_div,star,physical] at hh ⊢
  convert hh using 1
  congr! 12

theorem centered_star (c : Cut) {p : ℕ} [Fact p.Prime] (hp : lowerAnchor c ≤ p)
    (hp3 : p%4=3) (W : Target.Weil) (M : Target.MovingRoot)
    (hne : (injLabellings (ZMod p) (physical c).G).Nonempty) :
    let H := l2Map ((physical c).halfLaw hne) (star c p)
    let e := cutOne (physical c) hne
    ‖H-⟪e,H⟫_ℝ • e‖ ≤ rp p*(marginalPrice c:ℝ) := by
  cases c with
  | chamber => exact norm20 hp hp3 W M hne
  | layer => exact norm22 hp hp3 W M hne

end Sarkozy.RecordInduction.UpperPrime.RootFrame
