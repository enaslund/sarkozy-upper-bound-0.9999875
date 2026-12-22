module

public import Supplement.SelectedUpperRowOrdinaryLayerVerified

/-! Each normalized covariance differs from its own strict star form by at most one inverse square root. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Joint
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.Labellings Sarkozy.JointRows Sarkozy.ExtractionK Sarkozy.Peyre
open PinnedSites (expectation)
open ReservedFold (cov)
variable {p : ℕ} [Fact p.Prime]

noncomputable abbrev sk (p : ℕ) [Fact p.Prime] (s : Bool) := Coll.starKer (F:=ZMod p) (matrix s)
abbrev nonstarPrice (s : Bool) : ℝ := 600*(2:ℝ)^(if s then 72 else 48 : ℕ)

private theorem error_price (s : Bool) {r : ℝ} (hr0 : 0≤r) (hr : r≤1/10^30) :
    RowsA.cconst (100000*r) (180*r) ((nonstarPrice s+589824)*r^2) (100000*r) ≤ r := by
  have e : 100000*r≤1/1000 := by linarith
  have hd : 0<1-100000*r := by linarith
  have r2 := mul_le_mul_of_nonneg_right hr hr0
  have n : nonstarPrice s≤3*10^24 := by cases s <;> norm_num [nonstarPrice]
  have a : (100000*r*(180*r)+(nonstarPrice s+589824)*r^2)/(1-100000*r)≤r/2 := by
    rw [div_le_iff₀ hd]
    nlinarith only [r2,mul_le_mul_of_nonneg_right n (sq_nonneg r),hr0]
  have c : (100000*r)^2/(1-100000*r)^2≤r/2 := by
    rw [div_le_iff₀ (pow_pos hd _)]
    have z := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1-1/1000) (show 1-1/1000≤1-100000*r by linarith) 2
    nlinarith only [mul_le_mul_of_nonneg_right z hr0,r2,hr0]
  unfold RowsA.cconst
  linarith only [a,c]

theorem chart_error (hp : cutoff≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) {b : Flat p}
    (hb : Function.Injective b) (h4 : Sarkozy.Extraction.FourCycleBound p) (s : Bool) (f g : Flat p→ℝ) :
    let μ := law hp W hb
    let D := matrix s
    let r := (√(p:ℝ))⁻¹
    |kf μ (RowsA.chartKernel μ (Coll.rawKer D)) f g-kf μ (sk p s) (cen μ f) (cen μ g)|≤
      r*nrm μ f*nrm μ g := by
  intro μ D r
  have hr := rate hp
  have star : PerpBound μ (sk p s) (180*r) := by
    intro u v hu hv
    apply (strict_star hp h3 W hb s (OrdinaryLayer.scalar h3 s) u v hu hv).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show lead s+42/100≤180 by cases s <;> norm_num [lead]) (by positivity)) (FiveType.nrm_nonneg _ _)) (FiveType.nrm_nonneg _ _)
  have ns := nonstar_matrix s hp W h4 _ (cap b) _ (pin_signs hb) (pin_mem b) (fun i=>(pin_degree hb i).le) μ (fun _=>rfl)
  have col := collision_matrix s hp W _ (cap b) _ (pin_signs hb) (pin_mem b) (fun i=>(pin_degree hb i).le) μ (fun _=>rfl)
  obtain ⟨mass,m₁,m₂⟩ := first_moments_matrix hp W hb s
  have v := RowsA.row_error_bound μ (Coll.rawKer D) (sk p s) (Coll.nsKer D) (pinKer D)
    (fun x y _ _=>Coll.rawKer_expansion D x y) mass (by dsimp only [r] at *; linarith)
    (show 0≤180*r by positivity) star ns col (N:=(nonstarPrice s+589824)*r^2) (by change nonstarPrice s*r^2+589824*r^2≤_; ring_nf; rfl) m₁ m₂ f g
  exact v.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (error_price s (by positivity) hr)
    (FiveType.nrm_nonneg _ _)) (FiveType.nrm_nonneg _ _))

theorem cov_error (hp : cutoff≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) {b : Flat p}
    (hb : Function.Injective b) (h4 : Sarkozy.Extraction.FourCycleBound p) (s : Bool)
    (P : FiniteLaw (Flat p×Flat p)) (H : FlatPair P b (matrix s)) (f g : Flat p→ℝ) :
    let μ := law hp W hb
    let r := (√(p:ℝ))⁻¹
    |cov P f g-kf μ (sk p s) (cen μ f) (cen μ g)|≤r*nrm μ f*nrm μ g := by
  intro μ r
  obtain ⟨q,q0,h⟩ := scaled hp W hb (matrix s) (signs s) P H
  obtain ⟨_,eq⟩ := expectation q0 h
  have form := chart_error hp h3 W hb h4 s f g
  change |kf μ (RowsA.chartKernel μ (Coll.rawKer (matrix s))) f g - kf μ (sk p s) (cen μ f) (cen μ g)|≤_ at form
  rw [chart_form,dens1_moment,dens2_moment,eq,eq,eq] at form
  simpa only [ReservedFold.cov,mul_one,one_mul] using form

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Joint
