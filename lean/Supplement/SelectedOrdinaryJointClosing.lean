module

public import Supplement.SelectedOrdinaryJointRestricted

/-! Combine the coupled stars with the two physical chart errors and
transfer to the exact matching marginal of the ordinary two-layer L row. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Joint
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.JointRows Sarkozy.Labellings
variable {p : ℕ} [Fact p.Prime]

open ReservedFold (cov)
theorem pair_of_chart (r eE eF aN price : ℝ) (r0 : 0≤r) (ef0 : 0≤eF) (u0 : 0≤166+eE+eF)
    (paid : (166+eE+eF)*aN^2≤price) (η : FiniteLaw (Flat p))
    (PE PF : FiniteLaw (Flat p×Flat p)) (f g : Flat p→ℝ)
    (err : ∀u,|cov PE u u-kf η (sk p false) (cen η u) (cen η u)|≤eE*r*nrm η u^2)
    (fold : |cov PF f g-kf η (sk p true) (cen η f) (cen η g)|≤eF*r*nrm η f*nrm η g)
    (norm : ∀u,nrm η u≤aN*nrm (Thin.left PE) u)
    (joint : -(166*r)*(nrm η (cen η f)^2+nrm η (cen η g)^2)≤
       kf η (sk p false) (cen η f) (cen η f)+kf η (sk p false) (cen η g) (cen η g)+2*kf η (sk p true) (cen η f) (cen η g)) :
    let N := nrm (Thin.left PE)
    (-(price*r)*(N f^2+N g^2)≤cov PE f f+cov PE g g+2*cov PF f g) := by
  intro N
  let a := nrm η f
  let b' := nrm η g
  let A := nrm η (cen η f)
  let B := nrm η (cen η g)
  let E1 := kf η (sk p false) (cen η f) (cen η f)
  let E2 := kf η (sk p false) (cen η g) (cen η g)
  let F := kf η (sk p true) (cen η f) (cen η g)
  have hF : |cov PF f g-F|≤eF*r*a*b' := fold
  have hA : A≤a := RowsA.nrm_cen_le η f
  have hB : B≤b' := RowsA.nrm_cen_le η g
  have hss : A^2+B^2≤a^2+b'^2 :=
    add_le_add (pow_le_pow_left₀ (FiveType.nrm_nonneg _ _) hA 2) (pow_le_pow_left₀ (FiveType.nrm_nonneg _ _) hB 2)
  have hss' : a^2+b'^2≤(aN*N f)^2+(aN*N g)^2 :=
    add_le_add (pow_le_pow_left₀ (FiveType.nrm_nonneg _ _) (norm f) 2) (pow_le_pow_left₀ (FiveType.nrm_nonneg _ _) (norm g) 2)
  have e1 := (abs_le.mp (err f)).1
  have e2 := (abs_le.mp (err g)).1
  have ef := (abs_le.mp hF).1
  change -(eE*r*a^2)≤cov PE f f-E1 at e1
  change -(eE*r*b'^2)≤cov PE g g-E2 at e2
  have u := mul_le_mul_of_nonneg_left hss (show 0≤166*r by positivity)
  have v := mul_le_mul_of_nonneg_left hss' (mul_nonneg u0 r0)
  have w := mul_le_mul_of_nonneg_right paid (mul_nonneg r0 (add_nonneg (sq_nonneg (N f)) (sq_nonneg (N g))))
  change -(166*r)*(A^2+B^2)≤E1+E2+2*F at joint
  nlinarith only [e1,e2,ef,joint,u,v,w,mul_nonneg (mul_nonneg ef0 r0) (sq_nonneg (a-b'))]

theorem pair_form (hp : cutoff≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (moving : Target.MovingRoot) {b : Flat p}
    (hb : Function.Injective b) (h4 : Sarkozy.Extraction.FourCycleBound p)
    (PE PF : FiniteLaw (Flat p×Flat p)) (pe : FlatPair PE b matchSign) (pf : FlatPair PF b sign) (f g : Flat p→ℝ) :
    let r := (√(p:ℝ))⁻¹
    let N := nrm (Thin.left PE)
    (-((169)*r)*(N f^2+N g^2)≤cov PE f f+cov PE g g+2*cov PF f g) := by

  intro r N
  let η := law hp W hb
  apply pair_of_chart r 1 1 (1001/1000) 169 (by positivity) (by norm_num) (by norm_num) (by norm_num) η PE PF f g
  · intro u;exact (cov_error hp h3 W hb h4 false PE pe u u).trans_eq (by ring)
  · simpa only [one_mul] using cov_error hp h3 W hb h4 true PF pf f g
  · exact matching_norm hp W hb PE pe
  · exact strict_stars hp h3 W moving hb (cen η f) (cen η g) (expect_cen ..) (expect_cen ..)

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Joint
