module

public import Sarkozy.SpectralD.RootChecks
public import Sarkozy.SpectralD.CxErrors
public import Sarkozy.UpperCapsPaper.FirstBandRouteB
public import Sarkozy.UpperCapsPaper.HistoricalLL22

/-! # Physical root geometry at the nineteen historical thresholds

The least threshold is 2^47. Bounding the degree-20 count error at the perfect square
10^14 also proves the count and nonemptiness hypotheses used at the first band.
-/

@[expose] public section

namespace Sarkozy.SpectralD.Root

open Sarkozy.Labellings

/-- The full 72-vertex graph has its required count error strictly below one throughout
the historical domain. -/
theorem coarseErr_root_lt_two47 {p : ℕ} (hp : 2^47 ≤ p) :
    TraceMixing.coarseErr p 20 72 < 1 := by
  have hq : (10000000 : ℝ)^2 ≤ p := by
    calc
      (10000000 : ℝ)^2 ≤ (2 : ℝ)^47 := by norm_num
      _ ≤ (p : ℝ) := by exact_mod_cast hp
  refine lt_of_le_of_lt (coarseErr_antitone (by positivity) hq 20 72) ?_
  unfold TraceMixing.coarseErr
  rw [Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 10000000)]
  norm_num

variable {p : ℕ} [Fact p.Prime]

theorem LL20_low_nonempty (hp : 2^47 ≤ p) (hW : WeilBound (ZMod p)) :
    (injLabellings (ZMod p) LL20.G).Nonempty := by
  refine LL20.inj_nonempty hW card_slot.le (fun t ht => ?_)
  rw [LL20_Delta] at ht
  rw [ZMod.card]
  exact (TraceMixing.coarseErr_mono (by positivity) ht le_rfl).trans_lt (coarseErr_root_lt_two47 hp)

theorem LL22_low_nonempty (hp : 2^47 ≤ p) (hW : WeilBound (ZMod p)) :
    (injLabellings (ZMod p) LL22.G).Nonempty := by
  refine LL22.inj_nonempty hW card_slot.le (fun t ht => ?_)
  rw [LL22_Delta] at ht
  rw [ZMod.card]
  exact (TraceMixing.coarseErr_mono (by positivity) ht le_rfl).trans_lt (coarseErr_root_lt_two47 hp)

theorem LL20_low_graphCountError (hp : 2^47 ≤ p) :
    ∀ i, SecondOrder.graphCountError (p := p) LL20.halfGraph i < 1 :=
  (Cx.errors_of_S1 LL20 card_slot.le LL20_hdeg (coarseErr_root_lt_two47 hp)).2.2.1

theorem LL22_low_graphCountError (hp : 2^47 ≤ p) :
    ∀ i, SecondOrder.graphCountError (p := p) LL22.halfGraph i < 1 :=
  (Cx.errors_of_S1 LL22 card_slot.le LL22_hdeg (coarseErr_root_lt_two47 hp)).2.2.1

end Sarkozy.SpectralD.Root

namespace Sarkozy.UpperCapsPaper

open Labellings Extraction SecondOrder InfluenceGlue Spectral SpectralD SpectralD.Root
open scoped InnerProductSpace

theorem low_of_historical_anchor (j : Fin 19) {p : ℕ} (hp : ((ll20Row j).1 : ℝ) ≤ p) :
    2 ^ 47 ≤ p := by
  have hq : (2 : ℝ) ^ 47 ≤ ((ll20Row j).1 : ℝ) := by exact_mod_cast (ll20Anchors_sorted j).1
  exact_mod_cast hq.trans hp

/-- The historical partition bounds both LL22 operator norms with a defined law at
every anchor. Its coefficient and four-cycle hypotheses are the original ones. -/
theorem HistoricalPartition22.operator_bounds_at_anchor (P : HistoricalPartition22) (j : Fin 19)
    {p : ℕ} [Fact p.Prime] (hW : WeilBound (ZMod p)) (h4 : FourCycleBound p)
    (hp : ((ll20Row j).1 : ℝ) ≤ p) :
    let hne := LL22_low_nonempty (low_of_historical_anchor j hp) hW
    let B := historicalPolynomial22 j (Real.sqrt p)⁻¹
    ‖LinearMap.toContinuousLinearMap (Cx.nsOp LL22 hne)‖ ≤ B ∧
    ‖LinearMap.toContinuousLinearMap (Cx.kernelOpC (LL22.halfLaw hne).weight
      (Cx.nsKer (p := p) LL22))‖ ≤ B := by
  have hlow := low_of_historical_anchor j hp
  exact P.operator_bounds j hW (by omega) h4 hp (LL22_low_nonempty hlow hW)

namespace StarPivot

theorem low_of_firstBand {p : ℕ} (hp : firstBand ≤ p) : 2^47 ≤ p :=
  (by norm_num [firstBand] : 2^47 ≤ firstBand).trans hp

/-- The corrected first LL20 cap with existence of the sampling law and its
vertex count bounds proved at the actual band threshold. -/
theorem LL20_first_physical_cap_of_low_geometry {p : Nat} [Fact p.Prime]
    (hp : firstBand ≤ p) (hp3 : p % 4 = 3) (hW : Target.Weil) (hMR : Target.MovingRoot)
    (h4 : FourCycleBound p) (hA : NonstarAnchorTables) (g : ℝ)
    (hG : g ≤ 12846887531/1000000)
    (hC : ‖LinearMap.toContinuousLinearMap (Cx.kernelOpC
      (LL20.halfLaw (LL20_low_nonempty (low_of_firstBand hp)
        (weilBound_of_target hW p (by omega)))).weight (Cx.collKer (p := p) LL20))‖ ≤
          (1 / Real.sqrt p)*(18594798/1000000)) :
    let W := weilBound_of_target hW p (by omega : p ≠ 2)
    let hne := LL20_low_nonempty (low_of_firstBand hp) W
    let he := LL20_low_graphCountError (low_of_firstBand hp)
    let r := 1 / Real.sqrt p
    let N := ‖LinearMap.toContinuousLinearMap (Cx.kernelOpC (LL20.halfLaw hne).weight
      (Cx.nsKer (p := p) LL20))‖
    let C := ‖LinearMap.toContinuousLinearMap (Cx.kernelOpC (LL20.halfLaw hne).weight
      (Cx.collKer (p := p) LL20))‖
    let L := graphPinned W LL20.halfGraph (LL20.half_nonempty hne) he
    let e := l2Map (pinnedLaw L) (fun _ => 1)
    let H := l2Map (pinnedLaw L) (starFunction LL20.Nset (starCoef (p := p) LL20))
    let M := ‖H - ⟪e,H⟫_ℝ • e‖
    let z := ‖⟪e,H⟫_ℝ‖
    0 < 1-2*z-N-C ∧ 0 < 1-g*r ∧
      ((M+N+C)/(r*(1-2*z-N-C)))^2 / (1-g*r) < 252265000 :=
  LL20_first_physical_cap hp hp3 hW hMR h4 hA
    (LL20_low_nonempty (low_of_firstBand hp) (weilBound_of_target hW p (by omega)))
    (LL20_low_graphCountError (low_of_firstBand hp)) g hG hC

end StarPivot
end Sarkozy.UpperCapsPaper
