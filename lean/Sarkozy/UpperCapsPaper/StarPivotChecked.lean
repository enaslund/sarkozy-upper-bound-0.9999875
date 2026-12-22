module

public import Sarkozy.UpperCapsPaper.StarPivotPhysical
public import Sarkozy.UpperCapsPaper.StarPivotReconstruction

/-! # First-band bounds for the centred physical star and its mean -/

@[expose] public section

namespace Sarkozy.UpperCapsPaper.StarPivot

open Sarkozy.SpectralD.Root Sarkozy.SecondOrder Sarkozy.InfluenceGlue Sarkozy.Spectral
open scoped InnerProductSpace

/-- The centred norm and mean of the same LL20 star under its pinned half law. -/
theorem LL20_first_star {p : Nat} [Fact p.Prime] (hp : firstBand ≤ p) (hp3 : p % 4 = 3)
    (hW : Target.Weil) (hMR : Target.MovingRoot)
    (hne : (Labellings.injLabellings (ZMod p) LL20.halfGraph).Nonempty)
    (he : ∀ i, graphCountError (p := p) LL20.halfGraph i < 1) :
    let hp2 : p ≠ 2 := by omega
    let W := Labellings.weilBound_of_target hW p hp2
    let L := graphPinned W LL20.halfGraph hne he
    let one := l2Map (pinnedLaw L) (fun _ => 1)
    let H := l2Map (pinnedLaw L) (starFunction LL20.Nset (starCoef (p := p) LL20))
    ‖H - ⟪one,H⟫_ℝ • one‖ ≤ (1 / Real.sqrt p) * (312682963 / 100000) ∧
      ‖⟪one,H⟫_ℝ‖ ≤ (1 / Real.sqrt p)^2 * 2359270230 := by
  let hp2 : p ≠ 2 := by omega
  let W := Labellings.weilBound_of_target hW p hp2
  let L := graphPinned W LL20.halfGraph hne he
  obtain ⟨hm,hz⟩ := direct_star_inputs_two_orders LL20_normLinear LL20_meanLinear
    hW hMR hp2 L LL20.Nset (starCoef (p := p) LL20)
  exact ⟨hm.trans (LL20_norm_physical hp hp3 W hne he LL20_normRows_agree),
         hz.trans (LL20_mean_physical hp hp3 W hne he LL20_meanRows_agree)⟩

/-- The centred norm and mean of the same LL22 star under its pinned half law. -/
theorem LL22_first_star {p : Nat} [Fact p.Prime] (hp : firstBand ≤ p) (hp3 : p % 4 = 3)
    (hW : Target.Weil) (hMR : Target.MovingRoot)
    (hne : (Labellings.injLabellings (ZMod p) LL22.halfGraph).Nonempty)
    (he : ∀ i, graphCountError (p := p) LL22.halfGraph i < 1) :
    let hp2 : p ≠ 2 := by omega
    let W := Labellings.weilBound_of_target hW p hp2
    let L := graphPinned W LL22.halfGraph hne he
    let one := l2Map (pinnedLaw L) (fun _ => 1)
    let H := l2Map (pinnedLaw L) (starFunction LL22.Nset (starCoef (p := p) LL22))
    ‖H - ⟪one,H⟫_ℝ • one‖ ≤ (1 / Real.sqrt p) * (118422565 / 100000) ∧
      ‖⟪one,H⟫_ℝ‖ ≤ (1 / Real.sqrt p)^2 * 1058941073 := by
  let hp2 : p ≠ 2 := by omega
  let W := Labellings.weilBound_of_target hW p hp2
  let L := graphPinned W LL22.halfGraph hne he
  obtain ⟨hm,hz⟩ := direct_star_inputs_two_orders LL22_normLinear LL22_meanLinear
    hW hMR hp2 L LL22.Nset (starCoef (p := p) LL22)
  exact ⟨hm.trans (LL22_norm_physical hp hp3 W hne he LL22_normRows_agree),
         hz.trans (LL22_mean_physical hp hp3 W hne he LL22_meanRows_agree)⟩

end Sarkozy.UpperCapsPaper.StarPivot
