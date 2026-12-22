module

public import Supplement.SelectedUpperRootHistoricalLowLayerPivot
public import Supplement.SelectedUpperRootHistoricalLowKernel
public import Supplement.SelectedUpperRootHistoricalLowClosing

/-! The 301 improved LL22 layer caps at actual primes in the low bands. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.RootFrame.LowLayer

open Finset Sarkozy.SpectralC Sarkozy.SpectralD Sarkozy.Spectral Sarkozy.Labellings Sarkozy.InfluenceGlue
open Sarkozy.HistoricalHigh.LowInterpolation Sarkozy.UpperCapsPaper.StarPivot Coincidence.Ordered
open LowChamber (q rate floor)
open scoped InnerProductSpace

private theorem product_nonneg (b : Fin 301) {p : ℕ} (hr : rp p≤(q b:ℝ)) : 0≤(LayerOrder.product (q b):ℝ) := by
  unfold LayerOrder.product
  push_cast
  apply List.prod_nonneg
  intro x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp hy
  push_cast
  exact add_nonneg zero_le_one (Low.error_nonneg _ hr _ _)

theorem forms (b : Fin 301) {p : ℕ} [Fact p.Prime] (hp : Band.start b≤p) (paid : HistoricalGrid.Paid .layer)
    (hp3 : p%4=3) (W : Target.Weil) (M : Target.MovingRoot) (F : Target.FourCycle)
    (hne : (injLabellings (ZMod p) (physical .layer).G).Nonempty) (v : Space .layer p) :
    -(((params (Band.original b) .layer).g:ℝ)*rp p)*‖v‖^2 ≤ ⟪v,cutOp (physical .layer) hne v⟫_ℝ ∧
      ⟪v,cutOp (physical .layer) hne v⟫_ℝ ≤ (1+((params (Band.original b) .layer).B:ℝ)/p)*‖v‖^2 := by
  have hmin := (floor b).trans hp
  have h47 := (show 2^47≤firstBand by decide).trans hmin
  have hp2 : p≠2 := by omega
  have hw := weilBound_of_target W p hp2
  have hf := DLK.fourCycleBound (p:=p) F hp2
  have hr := rate b hp
  have hq := (show 0≤rp p by unfold rp; positivity).trans hr
  have hR := R_nonneg b
  obtain ⟨hd,hpR⟩ := count_price b
  let C := Low.coefficientWith .layer (q b) (LayerOrder.product (q b))
  have hC : 0≤(C:ℝ) := by
    have h0 := product_nonneg b hr
    have h1 := Low.product_nonneg .layer (q b) hr 1
    have h2 := Low.full_nonneg (q b)
    have hD := (Low.lint .layer (q b) hr hd).1
    unfold C Low.coefficientWith
    push_cast
    positivity
  have hcap (u : Space .layer p) := Low.operator_with .layer (q b) hr hd h47 _ (LayerOrder.pair _ hr)
      hp3 hw hne u
  have hpR' : LowKernel.unit .layer b (q b:ℝ)/(Sharp.divisor .ll22 b:ℝ)+(C:ℝ)*(q b:ℝ) ≤ (R b:ℝ) := by
    have h := (Rat.cast_le (K:=ℝ)).mpr hpR
    unfold unitPoly at h
    push_cast at h
    exact h
  have hrem := LowKernel.residual .layer b hp paid hw hf hne hr hC hpR' hcap
  have hZ : (z b:ℝ)≤Cx.Z0 (physical .layer) hne := by
    unfold z
    push_cast
    exact LowKernel.normalizer .layer hmin hp3 W M hne hr hR hrem
  obtain ⟨hz,he,ha,hi,hB⟩ := priced b
  have hzR : 0<(z b:ℝ) := by exact_mod_cast hz
  have hε : 0≤(epsilon b:ℝ) := by unfold epsilon; push_cast; exact div_nonneg (mul_nonneg hR hq) hzR.le
  have hg : ∀ i : Fin 301,0≤(params (Band.original i) .layer).g := by decide +kernel
  apply LowClosing.forms .layer (by omega) hp3 hw hne hr hR hzR (by exact_mod_cast he) hε (by exact_mod_cast hg b)
    (m:=(marginal b:ℝ)) (mix:=(mixed b:ℝ))
  · unfold mixed; push_cast; rfl
  · unfold epsilon; push_cast; rfl
  · exact_mod_cast ha
  · exact_mod_cast hi
  · exact_mod_cast hB
  · exact hZ
  · exact centered b hp hp3 W M hne
  · exact hrem

end Sarkozy.RecordInduction.UpperPrime.RootFrame.LowLayer
