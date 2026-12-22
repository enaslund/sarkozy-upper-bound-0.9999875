module

public import Supplement.SelectedUpperRowTwinMatchTailRows
public import Supplement.SelectedUpperRowTwinMatchTailReference

/-! The true centered matching covariance differs from the matching star
on its strictly injective pinned reference by a quadratic-order error. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.Twin.MatchTail
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.Labellings Sarkozy.JointRows Sarkozy.ExtractionK
open LayerFold (Flat expectation)
open ReservedFold (cov)
variable {p : ℕ} [Fact p.Prime]

private theorem error_price {r : ℝ} (hr : r≤1/10000000) :
    RowsA.cconst (85*r) (11*r) (17664*r^2) (85*r) ≤ 26100*r^2 := by
  have e : 85*r≤1/1000 := by linarith
  have hd : 0<1-85*r := by linarith
  have a : (85*r*(11*r)+17664*r^2)/(1-85*r)≤18700*r^2 := by
    rw [div_le_iff₀ hd]
    nlinarith only [mul_le_mul_of_nonneg_right e (sq_nonneg r),sq_nonneg r]
  have c : (85*r)^2/(1-85*r)^2≤7300*r^2 := by
    rw [div_le_iff₀ (pow_pos hd _)]
    have hden := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1-1/1000) (by linarith : 1-1/1000≤1-85*r) 2
    nlinarith only [mul_le_mul_of_nonneg_right hden (sq_nonneg r),sq_nonneg r]
  unfold RowsA.cconst
  linarith only [a,c,sq_nonneg r]

theorem cov_error (hp : 10^14≤p) (big : cutoff≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) {b : Flat p}
    (hb : Function.Injective b) (h4 : Sarkozy.Extraction.FourCycleBound p)
    (PE : FiniteLaw (Flat p×Flat p)) (pe : FlatPair PE b matchSign) (f g : Flat p→ℝ) :
    let μ := law hp W hb
    let r := (√(p:ℝ))⁻¹
    |cov PE f g-kf μ (Joint.sk p false) (cen μ f) (cen μ g)|≤26100*r^2*nrm μ f*nrm μ g := by
  intro μ r
  let K := Coll.rawKer (F:=ZMod p) matchSign
  let S := Coll.starKer (F:=ZMod p) matchSign
  have hr := RowFoldE.inv_sqrt_le hp
  have star : PerpBound μ S (11*r) := by
    intro u v hu hv
    apply (strict_star hp big h3 W hb u v hu hv).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by norm_num : (1092820341/10^8:ℝ)≤11) (by positivity)) (FiveType.nrm_nonneg _ _)) (FiveType.nrm_nonneg _ _)
  have ns := Fold.nonstar_matrix false hp W h4 _ (cap b) _ (pin_signs hb) (pin_mem b) (pin_degree hb) μ (fun _=>rfl)
  have col := Fold.collision_matrix false hp W _ (cap b) _ (pin_signs hb) (pin_mem b) (pin_degree hb) μ (fun _=>rfl)
  obtain ⟨m,l,t⟩ := moments hp W hb
  obtain ⟨q,q0,h⟩ := Twin.scaled hp W hb matchSign (signs false) PE pe
  obtain ⟨_,eq⟩ := expectation q0 h
  have v := RowsA.row_error_bound μ K S (Coll.nsKer matchSign) (pinKer matchSign)
    (fun x y _ _=>Coll.rawKer_expansion matchSign x y) m (by dsimp only [r] at *; linarith)
    (show 0≤11*r by positivity) star ns col (N:=17664*r^2) (by change 8448*r^2+9216*r^2≤_;ring_nf;rfl) l t f g
  have chart : |kf μ (RowsA.chartKernel μ K) f g-kf μ S (cen μ f) (cen μ g)|≤26100*r^2*nrm μ f*nrm μ g :=
    v.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (error_price hr)
      (FiveType.nrm_nonneg _ _)) (FiveType.nrm_nonneg _ _))
  rw [chart_form,dens1_moment,dens2_moment,eq,eq,eq] at chart
  simpa only [ReservedFold.cov,mul_one,one_mul,S,Joint.sk,matrix,Bool.false_eq_true,↓reduceIte] using chart

end Sarkozy.RecordInduction.UpperPrime.JointRows.Twin.MatchTail
