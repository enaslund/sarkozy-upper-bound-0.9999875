module

public import Supplement.SelectedUpperRootRowMeans
public import Sarkozy.F3Kernel.ProductionOperators
public import Sarkozy.SpectralD.CollisionOperators

/-! High-prime residuals for the two physical roots, combining the certified
three-coefficient production polynomials with the collision bound. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.RootFrame

open Sarkozy.SpectralC Sarkozy.SpectralD Sarkozy.Spectral Sarkozy.Labellings Sarkozy.Extraction Sarkozy.F3Kernel
open scoped InnerProductSpace

def lowerAnchor : Cut → ℕ | .chamber => 2^66 | .layer => 2^67
def lowerScale : Cut → ℕ | .chamber => 2^33 | .layer => 12000000000
def residualPrice : Cut → ℕ | .chamber => 14 | .layer => 9
def lowerPrice : Cut → ℕ | .chamber => 109 | .layer => 44

variable (c : Cut) {p : ℕ} [Fact p.Prime]

theorem anchor64 : 2^64 ≤ lowerAnchor c := by cases c <;> decide +kernel

omit [Fact p.Prime] in
theorem high_rate (hp : lowerAnchor c ≤ p) : rp p ≤ (lowerScale c:ℝ)⁻¹ := by
  have hs : (lowerScale c)^2 ≤ lowerAnchor c := by cases c <;> decide +kernel
  have hz : 0 < (lowerScale c:ℝ) := by cases c <;> norm_num [lowerScale]
  have hh : (lowerScale c:ℝ)^2 ≤ p := by exact_mod_cast hs.trans hp
  simpa only [rp,one_div] using one_div_le_one_div_of_le hz ((Real.le_sqrt hz.le (by positivity)).mpr hh)

theorem residual (hp : lowerAnchor c ≤ p) (hw : WeilBound (ZMod p)) (h4 : FourCycleBound p)
    (hne : (injLabellings (ZMod p) (physical c).G).Nonempty) (v u : Space c p) :
    |⟪v,Cx.nsOp (physical c) hne u-Cx.collOp (physical c) hne u⟫_ℝ| ≤ ((residualPrice c:ℝ)*rp p)*(‖v‖*‖u‖) := by
  have h64 := (anchor64 c).trans hp
  have hA : productionAnchor ≤ p := by unfold productionAnchor; omega
  let cap := match c with | .chamber => coefficientCap20 | .layer => coefficientCap22
  have hn : ‖Cx.nsOp (physical c) hne u‖ ≤ productionPolynomial cap p*‖u‖ := by
    cases c with | chamber => exact LL20_nsOp_bound hw h4 hA hne u | layer => exact LL22_nsOp_bound hw h4 hA hne u
  have hc : ‖Cx.collOp (physical c) hne u‖ ≤ (2^35/(p:ℝ))*‖u‖ := by
    cases c with | chamber => exact LL20_collOp_bound hw h64 hne u | layer => exact LL22_collOp_bound hw h64 hne u
  have hr : 0 ≤ rp p := by unfold rp; positivity
  have hs := high_rate c hp
  have htest : normalizedProduction cap (lowerScale c:ℝ)⁻¹ + 2^35*(lowerScale c:ℝ)⁻¹ ≤ residualPrice c := by
    cases c <;> norm_num [lowerScale,residualPrice,cap,normalizedProduction,coefficientCap20,coefficientCap22]
  have hprice := (add_le_add (normalizedProduction_mono cap hr hs) (mul_le_mul_of_nonneg_left hs (by positivity : (0:ℝ)≤2^35))).trans htest
  have hsum : productionPolynomial cap p + 2^35/(p:ℝ) ≤ (residualPrice c:ℝ)*rp p := by
    rw [productionPolynomial_factor,div_eq_mul_inv,←rp_sq]
    change normalizedProduction cap (rp p)*rp p + 2^35*rp p^2 ≤ _
    nlinarith only [mul_le_mul_of_nonneg_right hprice hr]
  have he := (norm_sub_le _ _).trans (add_le_add hn hc)
  rw [←add_mul] at he
  exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_right hsum (norm_nonneg _))) (norm_nonneg _)).trans_eq (by ring))

end Sarkozy.RecordInduction.UpperPrime.RootFrame
