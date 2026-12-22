module

public import Supplement.SelectedUpperRootHistoricalMidpointData
public import Supplement.SelectedUpperRootHistoricalMidpointStar

/-! The signed, physical quadratic forms above the high midpoint starts. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.RootFrame.MidpointBounds
open Finset HistoricalGrid Coincidence.Ordered Sarkozy.HistoricalHigh Sarkozy.UpperCapsPaper.StarPivot
open Sarkozy.SpectralC Sarkozy.SpectralD Sarkozy.Spectral Sarkozy.Labellings Sarkozy.InfluenceGlue Sarkozy.Extraction
open scoped InnerProductSpace

private theorem form (c : Cut) {p : ℕ} [Fact p.Prime] (hp : 2^46≤p) (hp3 : p%4=3)
    (hw : WeilBound (ZMod p)) (hne : (injLabellings (ZMod p) (physical c).G).Nonempty)
    {q m R z mix g : ℝ}
    (hr : rp p≤q) (hR : 0≤R) (hz : 0<z) (hg : 0≤g)
    (mix_eq : mix=(m+R)/z)
    (ha : (MidpointFrame.raw c:ℝ)*(1+(MidpointFrame.feature c:ℝ)*q)+R ≤ g*z)
    (hi : R+mix^2*q*z≤g*z)
    (hZ : z ≤ Cx.Z0 (physical c) hne)
    (hstar : let H := l2Map ((physical c).halfLaw hne) (star c p)
             let e := cutOne (physical c) hne
             ‖H-⟪e,H⟫_ℝ • e‖ ≤ rp p*m)
    (residual : ∀ u v : Space c p, |⟪u,Cx.nsOp (physical c) hne v-Cx.collOp (physical c) hne v⟫_ℝ|
        ≤ (R*rp p)*‖u‖*‖v‖) (v : Space c p) :
    -(g*rp p)*‖v‖^2 ≤ ⟪v,cutOp (physical c) hne v⟫_ℝ := by
  let D := physical c
  let e := cutOne D hne
  let H := l2Map (D.halfLaw hne) (star c p)
  have hp2 : p≠2 := by omega
  have hr0 : 0≤rp p := by unfold rp; positivity
  have hmix (u : Space c p) (hu : ⟪u,e⟫_ℝ=0) :
      |⟪u,cutOp D hne e⟫_ℝ| ≤ (mix*rp p)*‖u‖ := by
    have hs : |⟪u,starOp D hne e⟫_ℝ| ≤ (rp p*m)*‖u‖ := by
      rw [stars_c _ hp2 hne,inner_add_right,inner_smul_right,hu,mul_zero,add_zero]
      have hc := abs_real_inner_le_norm u (H-⟪e,H⟫_ℝ • e)
      rw [inner_sub_right,inner_smul_right,hu,mul_zero,sub_zero] at hc
      exact hc.trans ((mul_le_mul_of_nonneg_left hstar (norm_nonneg u)).trans_eq (mul_comm ..))
    have he := residual u e
    rw [show ‖e‖=1 from norm_cutOne D hne,mul_one] at he
    rw [Cx.cutOp_eq_K0 _ hne,inner_smul_right,abs_mul,abs_of_nonneg (inv_nonneg.mpr (hz.trans_le hZ).le),
      Cx.K0_expansion _ hne hp2,inner_sub_right,inner_add_right,inner_add_right,inner_smul_right,
      hu,mul_zero,zero_add,add_sub_assoc,←inner_sub_right]
    exact (mul_le_mul (inv_anti₀ hz hZ) ((abs_add_le _ _).trans (add_le_add hs he))
      (abs_nonneg _) (inv_nonneg.mpr hz.le)).trans_eq (by rw [mix_eq]; ring)
  have hrp := (Rat.cast_nonneg (K:=ℝ)).mpr (MidpointFrame.raw_nonneg c)
  apply Layer.lower_of_star_and_residual D hne hp2 (z:=z) (R:=R*rp p)
    (lam:=rp p*(MidpointFrame.raw c:ℝ)*(1+(MidpointFrame.feature c:ℝ)*rp p)) (δ:=mix*rp p)
    hz hZ (mul_nonneg hg hr0) (mul_nonneg hR hr0) _ _ _ _ hmix v
  · have hb := (add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left
      hr (Nat.cast_nonneg (MidpointFrame.feature c))) 1) hrp) R).trans ha
    nlinarith only [mul_le_mul_of_nonneg_right hb hr0]
  · have hb := (add_le_add_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr
      (sq_nonneg mix)) hz.le) R).trans hi
    nlinarith only [mul_le_mul_of_nonneg_right hb hr0]
  · intro u hu
    linarith only [(abs_le.mp (MidpointFrame.star_form c hp hp3 hw hne u hu)).1]
  · intro u
    have he := (abs_le.mp (residual u u)).1
    rw [mul_assoc (R*rp p),←sq] at he
    linarith only [he]

theorem lower (c : Cut) (i : Midpoint.Stage) {p : ℕ} [Fact p.Prime] (hp : start c i≤p) (paid : Paid c)
    (hp3 : p%4=3) (W : Target.Weil) (M : Target.MovingRoot) (F : Target.FourCycle)
    (hne : (injLabellings (ZMod p) (physical c).G).Nonempty) (v : Space c p) :
    -((g c i:ℝ)*rp p)*‖v‖^2 ≤ ⟪v,cutOp (physical c) hne v⟫_ℝ := by
  have hstage := (at_floor c i).trans hp
  have h52 : 2^52≤p := (show 2^52≤Midpoint.floor i by cases i <;> decide +kernel).trans hstage
  have hp2 : p≠2 := by omega
  have hw := weilBound_of_target W p hp2
  have hf := DLK.fourCycleBound (p:=p) F hp2
  have hs := rate c i hp
  have hr : 0≤rp p := by unfold rp; positivity
  obtain ⟨hR0,hC0,hd,hpr,hz,_,hg,ha,hi⟩ := prices c i
  have hR : 0≤(R c i:ℝ) := by exact_mod_cast hR0
  have hC : 0≤(collision c i:ℝ) := by exact_mod_cast hC0
  have hzR : 0<(z c i:ℝ) := by exact_mod_cast hz
  have hc (u : Space c p) : ‖Cx.collOp (physical c) hne u‖ ≤ ((collision c i:ℝ)/p)*‖u‖ := by
    cases c with
    | chamber => exact Low.operator .chamber (radius .chamber i) hs hd (by omega) hp3 hw hne u
    | layer => exact Low.operator_with .layer (radius .layer i) hs hd (by omega) _ (LayerOrder.pair _ hs) hp3 hw hne u
  let N (r : ℝ) := Midpoint.unit (histCut c) i r/(Midpoint.divisor (histCut c) i:ℝ)
  have hprR : N (radius c i:ℝ)+(collision c i:ℝ)*(radius c i:ℝ) ≤ (R c i:ℝ) := by
    dsimp [N,Midpoint.unit]
    unfold Midpoint.unit at hpr
    exact_mod_cast hpr
  have hmono : N (rp p)≤N (radius c i:ℝ) := by
    unfold N
    apply div_le_div_of_nonneg_right _ (Midpoint.divisor_pos _ _).le
    unfold Midpoint.unit
    gcongr
  have hsum := (add_le_add hmono (mul_le_mul_of_nonneg_left hs hC)).trans hprR
  have hns : ‖LinearMap.toContinuousLinearMap (Cx.nsOp (physical c) hne)‖ ≤ N (rp p)*rp p := by
    obtain ⟨_,_,_,gap,ordered,pl,ph⟩ := paid
    cases c <;> exact (Midpoint.norms gap ordered pl ph i hstage hw hf hne).1
  have rem (u v : Space c p) :
      |⟪u,Cx.nsOp (physical c) hne v-Cx.collOp (physical c) hne v⟫_ℝ| ≤ ((R c i:ℝ)*rp p)*‖u‖*‖v‖ := by
    have hn := (LinearMap.toContinuousLinearMap (Cx.nsOp (physical c) hne)).le_opNorm v
    have hn := hn.trans (mul_le_mul_of_nonneg_right hns (norm_nonneg v))
    have he := (norm_sub_le _ _).trans (add_le_add hn (hc v))
    have hh : N (rp p)*rp p + (collision c i:ℝ)/p ≤ (R c i:ℝ)*rp p := by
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
  exact form c (g:=(g c i:ℝ)) (by omega) hp3 hw hne hs hR hzR (by exact_mod_cast hg)
    (m:=1500) (mix:=(mix c i:ℝ)) (by unfold mix; push_cast; rfl)
    (by exact_mod_cast ha) (by exact_mod_cast hi) hZ (hstar.trans (mul_le_mul_of_nonneg_left hm hr)) rem v

end Sarkozy.RecordInduction.UpperPrime.RootFrame.MidpointBounds
