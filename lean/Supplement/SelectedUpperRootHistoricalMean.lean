module

public import Supplement.SelectedUpperRootPivotPhysical

/-! Quadratic decay of the mean on the physical half law. The signed pivot
order for this estimate is the distinct mean order in Certificate 27.9. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.RootFrame.HistoricalGrid

open Sarkozy.SecondOrder Sarkozy.UpperCapsPaper.StarPivot Sarkozy.SpectralD.Root Sarkozy.InfluenceGlue
open Sarkozy.SpectralC Sarkozy.SpectralD Sarkozy.Spectral Sarkozy.Labellings
open scoped InnerProductSpace

set_option maxRecDepth 20000 in
private theorem degree_values (c : Cut) (v : Site c) :
    (graphNbrs (physical c).halfGraph v).card=8 ∨ (graphNbrs (physical c).halfGraph v).card=10 := by
  cases c
  · change (graphNbrs SpectralD.Root.LL20.halfGraph v).card=8 ∨ (graphNbrs SpectralD.Root.LL20.halfGraph v).card=10
    have hv := (by decide +kernel : ∀ v : SpectralD.Root.LL20.cut.Half,
      Sarkozy.UpperCapsPaper.StarPivot.degree LL20_sigTable (slotCode v.1)=8 ∨ Sarkozy.UpperCapsPaper.StarPivot.degree LL20_sigTable (slotCode v.1)=10) v
    exact hv.imp ((LL20_degree v).trans ·) ((LL20_degree v).trans ·)
  · change (graphNbrs SpectralD.Root.LL22.halfGraph v).card=8 ∨ (graphNbrs SpectralD.Root.LL22.halfGraph v).card=10
    have hv := (by decide +kernel : ∀ v : SpectralD.Root.LL22.cut.Half,
      Sarkozy.UpperCapsPaper.StarPivot.degree LL22_sigTable (slotCode v.1/2)=8 ∨ Sarkozy.UpperCapsPaper.StarPivot.degree LL22_sigTable (slotCode v.1/2)=10) v
    exact hv.imp ((LL22_degree v).trans ·) ((LL22_degree v).trans ·)

theorem graph_error (c : Cut) {p : ℕ} [Fact p.Prime] (hp : firstBand≤p) (v : Site c) :
    graphCountError (p:=p) (physical c).halfGraph v < 1 := by
  let d := (graphNbrs (physical c).halfGraph v).card
  let w : Row := ⟨d,Group.zero,0,0⟩
  have h := graphCountError_row (p:=p) (physical c).halfGraph v w (nsites c) rfl (degree_values c v) hp
  have hr : 1/Real.sqrt p ≤ (rHi:ℝ) := (one_div_le_one_div_of_le
    (Real.sqrt_pos.2 (by norm_num [firstBand] : (0:ℝ)<firstBand))
    (Real.sqrt_le_sqrt (by exact_mod_cast hp))).trans firstBand_r_le
  have dd : d=8 ∨ d=10 := degree_values c v
  rcases dd with hd|hd <;> norm_num [w,Row.α,Row.β,hd,firstBand,rHi] at h hr <;> linarith

def meanPrice : Cut → ℕ | .chamber => 2359270230 | .layer => 1058941073

theorem absolute_mean (c : Cut) {p : ℕ} [Fact p.Prime] (hp : firstBand≤p) (hp3 : p%4=3)
    (W : Target.Weil) (M : Target.MovingRoot)
    (hne : (injLabellings (ZMod p) (physical c).G).Nonempty) :
    |⟪cutOne (physical c) hne,l2Map ((physical c).halfLaw hne) (star c p)⟫_ℝ| ≤
      rp p^2*(meanPrice c:ℝ) := by
  have e := graph_error c hp
  cases c
  · have h := (LL20_first_star hp hp3 W M (SpectralD.Root.LL20.half_nonempty hne) e).2
    simp only [Real.norm_eq_abs,one_div,rp,meanPrice,Nat.cast_ofNat,physical,star] at h ⊢
    convert h using 1
    congr! 12
  · have h := (LL22_first_star hp hp3 W M (SpectralD.Root.LL22.half_nonempty hne) e).2
    simp only [Real.norm_eq_abs,one_div,rp,meanPrice,Nat.cast_ofNat,physical,star] at h ⊢
    convert h using 1
    congr! 12

end Sarkozy.RecordInduction.UpperPrime.RootFrame.HistoricalGrid
