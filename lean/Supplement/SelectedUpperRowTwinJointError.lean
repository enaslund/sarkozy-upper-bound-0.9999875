module

public import Supplement.SelectedUpperRowTwinJointRestricted
public import Supplement.SelectedUpperRowTwinFoldNormalized

/-! The normalized covariance of each physical pair is approximated by its
own star around the same pinned matching reference. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.Twin.Joint
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.Labellings Sarkozy.JointRows Sarkozy.ExtractionK Sarkozy.Peyre
open LayerFold (Flat expectation)
open ReservedFold (cov)
variable {p : ℕ} [Fact p.Prime]

abbrev nonstarPrice (s : Bool) : ℝ := if s then 34603008 else 8448
abbrev errorPrice (s : Bool) : ℝ := if s then 37100000 else 2400000

private theorem error_price (s : Bool) {r : ℝ} (hr : r≤1/10000000) :
    RowsA.cconst (1500*r) (24*r) ((nonstarPrice s+9216)*r^2) (1500*r) ≤ errorPrice s*r^2 := by
  have e : 1500*r≤1/1000 := by linarith
  have hd : 0<1-1500*r := by linarith
  have a : (1500*r*(24*r)+(nonstarPrice s+9216)*r^2)/(1-1500*r)≤(if s then 34750000 else 100000)*r^2 := by
    rw [div_le_iff₀ hd]
    cases s <;> norm_num only [nonstarPrice,Bool.false_eq_true,↓reduceIte] <;>
      nlinarith only [mul_le_mul_of_nonneg_right e (sq_nonneg r),sq_nonneg r]
  have c : (1500*r)^2/(1-1500*r)^2≤2300000*r^2 := by
    rw [div_le_iff₀ (pow_pos hd _)]
    have hden := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1-1/1000) (by linarith : 1-1/1000≤1-1500*r) 2
    nlinarith only [mul_le_mul_of_nonneg_right hden (sq_nonneg r),sq_nonneg r]
  unfold RowsA.cconst
  cases s <;> norm_num only [nonstarPrice,errorPrice,Bool.false_eq_true,↓reduceIte] at * <;> linarith [sq_nonneg r]

theorem chart_error (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) {b : Flat p}
    (hb : Function.Injective b) (h4 : Sarkozy.Extraction.FourCycleBound p) (s : Bool) (f g : Flat p→ℝ) :
    let μ := law hp W hb
    let D := matrix s
    let r := (√(p:ℝ))⁻¹
    |kf μ (RowsA.chartKernel μ (Coll.rawKer D)) f g-kf μ (sk p s) (cen μ f) (cen μ g)|≤
      errorPrice s*r^2*nrm μ f*nrm μ g := by
  intro μ D r
  have hr := RowFoldE.inv_sqrt_le hp
  have star : PerpBound μ (sk p s) (24*r) := by
    cases s with
    | false => exact (reference_stars hp h3 W hb).1
    | true =>
      intro u v hu hv
      apply (Fold.strict_star hp h3 W hb u v hu hv).trans
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by norm_num : (198/10:ℝ)≤24) (by positivity)) (FiveType.nrm_nonneg _ _)) (FiveType.nrm_nonneg _ _)
  have ns := Fold.nonstar_matrix s hp W h4 _ (cap b) _ (pin_signs hb) (pin_mem b) (pin_degree hb) μ (fun _=>rfl)
  have col := Fold.collision_matrix s hp W _ (cap b) _ (pin_signs hb) (pin_mem b) (pin_degree hb) μ (fun _=>rfl)
  obtain ⟨mass,m₁,m₂⟩ := Fold.first_moments_matrix hp W hb s
  have v := RowsA.row_error_bound μ (Coll.rawKer D) (sk p s) (Coll.nsKer D) (pinKer D)
    (fun x y _ _=>Coll.rawKer_expansion D x y) mass (by dsimp only [r] at *; linarith)
    (show 0≤24*r by positivity) star ns col (N:=(nonstarPrice s+9216)*r^2) (by change nonstarPrice s*r^2+9216*r^2≤_; ring_nf; rfl) m₁ m₂ f g
  exact v.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (error_price s hr)
    (FiveType.nrm_nonneg _ _)) (FiveType.nrm_nonneg _ _))

theorem cov_error (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) {b : Flat p}
    (hb : Function.Injective b) (h4 : Sarkozy.Extraction.FourCycleBound p) (s : Bool)
    (P : FiniteLaw (Flat p×Flat p)) (H : FlatPair P b (matrix s)) (f g : Flat p→ℝ) :
    let μ := law hp W hb
    let r := (√(p:ℝ))⁻¹
    |cov P f g-kf μ (sk p s) (cen μ f) (cen μ g)|≤errorPrice s*r^2*nrm μ f*nrm μ g := by
  intro μ r
  obtain ⟨q,q0,h⟩ := Twin.scaled hp W hb (matrix s) (signs s) P H
  obtain ⟨_,eq⟩ := expectation q0 h
  have form := chart_error hp h3 W hb h4 s f g
  change |kf μ (RowsA.chartKernel μ (Coll.rawKer (matrix s))) f g - kf μ (sk p s) (cen μ f) (cen μ g)|≤_ at form
  rw [chart_form,dens1_moment,dens2_moment,eq,eq,eq] at form
  simpa only [ReservedFold.cov,mul_one,one_mul] using form

end Sarkozy.RecordInduction.UpperPrime.JointRows.Twin.Joint
