module

public import Supplement.SelectedUpperRootHistoricalWindowData

/-! The actual physical LL20 and LL22 lower forms above the shifted starts. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.RootFrame.Window
open Finset HistoricalGrid Coincidence.Ordered Sarkozy.HistoricalHigh.LowInterpolation Sarkozy.UpperCapsPaper.StarPivot
open Sarkozy.SpectralC Sarkozy.SpectralD Sarkozy.Spectral Sarkozy.Labellings Sarkozy.InfluenceGlue Sarkozy.Extraction
open scoped InnerProductSpace

private theorem cast_normalized (c : Cut) (i : I) (r : ℚ) :
    ((normalized c i r:ℚ):ℝ)=normalized c i (r:ℝ) := by
  by_cases hi : i.val<2 <;> simp [normalized,hi,LowKernel.unit,highUnit]

private theorem normalized_mono (c : Cut) (i : I) {r q : ℝ} (hr : 0≤r) (hs : r≤q) :
    normalized c i r ≤ normalized c i q := by
  unfold normalized
  split
  · apply div_le_div_of_nonneg_right _ (Sharp.divisor_pos _ _).le
    unfold LowKernel.unit
    gcongr
  · unfold highUnit
    gcongr

theorem nonstar (c : Cut) (i : I) {p : ℕ} [Fact p.Prime] (hp : start c i≤p) (paid : Paid c)
    (hw : WeilBound (ZMod p)) (hf : FourCycleBound p) (hne : (injLabellings (ZMod p) (physical c).G).Nonempty) :
    ‖LinearMap.toContinuousLinearMap (Cx.nsOp (physical c) hne)‖ ≤ normalized c i (rp p)*rp p := by
  unfold normalized
  split
  · apply (LowKernel.nonstar c 300 ((floors c i).2.1.trans hp) paid hw hf hne).trans_eq
    unfold Band.poly LowKernel.unit
    ring
  · apply (nonstar_norm c (stage i) ((floors c i).2.2.trans hp) paid hw hf hne).trans_eq
    unfold Sarkozy.HistoricalHigh.polynomial highUnit upperCoef
    norm_num only [sum_insert,show (2:ℕ) ∉ ({3,4}:Finset ℕ) by decide,show (3:ℕ) ∉ ({4}:Finset ℕ) by decide,sum_singleton]
    ring

theorem lower (c : Cut) (i : I) {p : ℕ} [Fact p.Prime] (hp : start c i≤p) (paid : Paid c)
    (hp3 : p%4=3) (W : Target.Weil) (M : Target.MovingRoot) (F : Target.FourCycle)
    (hne : (injLabellings (ZMod p) (physical c).G).Nonempty) (v : Space c p) :
    -((g c i:ℝ)*rp p)*‖v‖^2 ≤ ⟪v,cutOp (physical c) hne v⟫_ℝ := by
  have h52 := (floors c i).1.trans hp
  have hp2 : p≠2 := by omega
  have hw := weilBound_of_target W p hp2
  have hf := DLK.fourCycleBound (p:=p) F hp2
  have hs := rate c i hp
  have hr : 0≤rp p := by unfold rp; positivity
  obtain ⟨hR0,hC0,hd,hpr,hz,he,hg,ha,hi⟩ := prices c i
  have hR : 0≤(R c i:ℝ) := by exact_mod_cast hR0
  have hC : 0≤(collision c i:ℝ) := by exact_mod_cast hC0
  have hzR : 0<(z c i:ℝ) := by exact_mod_cast hz
  have hε0 : 0≤(eps c i:ℝ) := by
    unfold eps; push_cast; exact div_nonneg (mul_nonneg hR (hr.trans hs)) hzR.le
  have hc (u : Space c p) : ‖Cx.collOp (physical c) hne u‖ ≤ ((collision c i:ℝ)/p)*‖u‖ := by
    cases c with
    | chamber => exact Low.operator .chamber (radius .chamber i) hs hd (by omega) hp3 hw hne u
    | layer => exact Low.operator_with .layer (radius .layer i) hs hd (by omega) _ (LayerOrder.pair _ hs) hp3 hw hne u
  have hprR := (Rat.cast_le (K:=ℝ)).mpr hpr
  rw [Rat.cast_add,Rat.cast_mul,cast_normalized] at hprR
  have hsum := (add_le_add (normalized_mono c i hr hs) (mul_le_mul_of_nonneg_left hs hC)).trans hprR
  have rem (u v : Space c p) :
      |⟪u,Cx.nsOp (physical c) hne v-Cx.collOp (physical c) hne v⟫_ℝ| ≤ ((R c i:ℝ)*rp p)*‖u‖*‖v‖ := by
    have hn := (LinearMap.toContinuousLinearMap (Cx.nsOp (physical c) hne)).le_opNorm v
    have hn := hn.trans (mul_le_mul_of_nonneg_right (nonstar c i hp paid hw hf hne) (norm_nonneg v))
    have he := (norm_sub_le _ _).trans (add_le_add hn (hc v))
    have hh : normalized c i (rp p)*rp p + (collision c i:ℝ)/p ≤ (R c i:ℝ)*rp p := by
      rw [div_eq_mul_inv,←rp_sq]
      exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hsum hr)
    rw [←add_mul] at he
    exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left
      (he.trans (mul_le_mul_of_nonneg_right hh (norm_nonneg v))) (norm_nonneg u)).trans_eq (by ring))
  have hZ : (z c i:ℝ)≤Cx.Z0 (physical c) hne := by
    unfold z
    push_cast
    exact LowKernel.normalizer c (show firstBand ≤ p from (show firstBand≤2^52 by decide).trans h52)
      hp3 W M hne hs hR rem
  have hstar := HistoricalGrid.centered_star c .s52 (show HistoricalGrid.floor .s52≤p from h52) hp3 W M hne
  have hm : (HistoricalGrid.marginal c .s52:ℝ)≤1500 := by cases c <;> norm_num [HistoricalGrid.marginal]
  have h := LowClosing.forms c (g:=(g c i:ℝ)) (by omega) hp3 hw hne hs hR hzR (by exact_mod_cast he) hε0 (by exact_mod_cast hg)
    (m:=1500) (mix:=(mix c i:ℝ)) (by unfold mix; push_cast; rfl) (by unfold eps; push_cast; rfl)
    (by exact_mod_cast ha) (by exact_mod_cast hi) le_rfl hZ
    (hstar.trans (mul_le_mul_of_nonneg_left hm hr)) rem v
  exact h.1

end Sarkozy.RecordInduction.UpperPrime.RootFrame.Window
