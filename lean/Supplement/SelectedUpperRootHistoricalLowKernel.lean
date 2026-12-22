module

public import Supplement.SelectedUpperRootHistoricalDivisor

/-! Transfer the interpolated historical norms to a residual and an exact
normalization estimate for either physical cut. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.RootFrame.LowKernel

open Finset Sarkozy.UpperCapsPaper.StarPivot Sarkozy.InfluenceGlue Sarkozy.SpectralC Sarkozy.SpectralD
  Sarkozy.Spectral Sarkozy.Labellings Sarkozy.Extraction Sarkozy.ExtractionK
open Sarkozy.HistoricalHigh.LowInterpolation HistoricalGrid
open scoped InnerProductSpace

def unit {K : Type*} [Semiring K] (c : Cut) (b : Fin 301) (r : K) : K :=
  (Band.coeff (histCut c) b 0:K)*r+(Band.coeff (histCut c) b 1:K)*r^2+(Band.coeff (histCut c) b 2:K)*r^3

theorem nonstar (c : Cut) (b : Fin 301) {p : ℕ} [Fact p.Prime] (hp : Band.start b≤p) (paid : Paid c)
    (hw : WeilBound (ZMod p)) (hf : FourCycleBound p) (hne : (injLabellings (ZMod p) (physical c).G).Nonempty) :
    ‖LinearMap.toContinuousLinearMap (Cx.nsOp (physical c) hne)‖ ≤
      Band.poly (histCut c) b (rp p)/(Sharp.divisor (histCut c) b:ℝ) := by
  obtain ⟨_,_,_,span,order,lo,_⟩ := paid
  have hn : 0≤Band.poly (histCut c) b (rp p) := by unfold Band.poly rp; positivity
  have he := div_le_div_of_nonneg_left hn (Sharp.divisor_pos _ b) (Sharp.divisor_le (histCut c) b)
  cases c with
  | chamber => exact (Sharp.band_norm span order lo b hw hf hp hne).1.trans he
  | layer => exact (Sharp.band_norm span order lo b hw hf hp hne).1.trans he

theorem residual (c : Cut) (b : Fin 301) {p : ℕ} [Fact p.Prime] (hp : Band.start b≤p) (paid : Paid c)
    (hw : WeilBound (ZMod p)) (hf : FourCycleBound p) (hne : (injLabellings (ZMod p) (physical c).G).Nonempty)
    {q C R : ℝ} (hr : rp p≤q) (hC : 0≤C)
    (hprice : unit c b q/(Sharp.divisor (histCut c) b:ℝ)+C*q ≤ R)
    (coll : ∀ u : Space c p,‖Cx.collOp (physical c) hne u‖ ≤ (C/p)*‖u‖) (v u : Space c p) :
    |⟪v,Cx.nsOp (physical c) hne u-Cx.collOp (physical c) hne u⟫_ℝ| ≤ (R*rp p)*‖v‖*‖u‖ := by
  have hr0 : 0≤rp p := by unfold rp; positivity
  have hn := (LinearMap.toContinuousLinearMap (Cx.nsOp (physical c) hne)).le_opNorm u
  have hn := hn.trans (mul_le_mul_of_nonneg_right (nonstar c b hp paid hw hf hne) (norm_nonneg u))
  have hpq : unit c b (rp p) ≤ unit c b q := by unfold unit; gcongr
  have hpoly : Band.poly (histCut c) b (rp p)=unit c b (rp p)*rp p := by unfold Band.poly unit; ring
  have ht := (add_le_add (div_le_div_of_nonneg_right hpq (Sharp.divisor_pos _ b).le)
    (mul_le_mul_of_nonneg_left hr hC)).trans hprice
  have hsum : Band.poly (histCut c) b (rp p)/(Sharp.divisor (histCut c) b:ℝ)+C/p ≤ R*rp p := by
    rw [hpoly,div_eq_mul_inv C,←rp_sq]
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right ht hr0)
  have he := (norm_sub_le _ _).trans (add_le_add hn (coll u))
  rw [←add_mul] at he
  exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left
    (he.trans (mul_le_mul_of_nonneg_right hsum (norm_nonneg u))) (norm_nonneg v)).trans_eq (by ring))

theorem normalizer (c : Cut) {p : ℕ} [Fact p.Prime] (hp : firstBand≤p) (hp3 : p%4=3)
    (W : Target.Weil) (M : Target.MovingRoot) (hne : (injLabellings (ZMod p) (physical c).G).Nonempty)
    {q R : ℝ} (hr : rp p≤q) (hR : 0≤R)
    (res : ∀ u v : Space c p, |⟪u,Cx.nsOp (physical c) hne v-Cx.collOp (physical c) hne v⟫_ℝ| ≤ (R*rp p)*‖u‖*‖v‖) :
    1-2*(meanPrice c:ℝ)*q^2-R*q ≤ Cx.Z0 (physical c) hne := by
  let e := cutOne (physical c) hne
  have he := res e e
  have hu : ‖e‖=1 := norm_cutOne (physical c) hne
  have hh : ⟪e,e⟫_ℝ=1 := by rw [real_inner_self_eq_norm_sq,hu,one_pow]
  have hp2 : p≠2 := by unfold firstBand at hp; omega
  rw [inner_sub_right,hu,mul_one,mul_one] at he
  have hs := absolute_mean c hp hp3 W M hne
  change |⟪e,l2Map ((physical c).halfLaw hne) (star c p)⟫_ℝ| ≤ _ at hs
  have h := Cx.inner_K0_one (physical c) hne
  rw [Cx.K0_expansion (physical c) hne hp2,stars_c (physical c) hp2 hne] at h
  change ⟪e, ⟪e,e⟫_ℝ • e + (l2Map ((physical c).halfLaw hne) (star c p)+_ • e)+_ - _⟫_ℝ=_ at h
  rw [hh,one_smul,inner_sub_right,inner_add_right,inner_add_right,inner_add_right,inner_smul_right,hh,mul_one] at h
  have hr0 : 0≤rp p := by unfold rp; positivity
  have hsum := add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hr 2)
    (show 0≤2*(meanPrice c:ℝ) by positivity)) (mul_le_mul_of_nonneg_left hr hR)
  nlinarith only [h,(abs_le.mp hs).1,(abs_le.mp he).1,hsum]

end Sarkozy.RecordInduction.UpperPrime.RootFrame.LowKernel
