module

public import Supplement.SelectedUpperRowTwinJointError
public import Supplement.SelectedUpperRowTwinFoldVerified

/-! Combine the coupled stars with the two physical chart errors and
transfer to the exact matching marginal of the ordinary two-layer F row. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.Twin.Joint
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.JointRows Sarkozy.Labellings
variable {p : ℕ} [Fact p.Prime]

open LayerFold (Flat)
open ReservedFold (cov)
theorem pair_form (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) {b : Flat p}
    (hb : Function.Injective b) (h4 : Sarkozy.Extraction.FourCycleBound p)
    (PE PF : FiniteLaw (Flat p×Flat p)) (pe : FlatPair PE b matchSign) (pf : FlatPair PF b sign) (f g : Flat p→ℝ) :
    let r := (√(p:ℝ))⁻¹
    let N := nrm (Thin.left PE)
    (-((271/10)*r)*(N f^2+N g^2)≤cov PE f f+cov PE g g+2*cov PF f g) := by
  intro r N
  let η := law hp W hb
  let a := nrm η f
  let b' := nrm η g
  let A := nrm η (cen η f)
  let B := nrm η (cen η g)
  let E1 := kf η (sk p false) (cen η f) (cen η f)
  let E2 := kf η (sk p false) (cen η g) (cen η g)
  let F := kf η (sk p true) (cen η f) (cen η g)
  have hr : 0≤r := by positivity
  have rmax : r≤1/10000000 := RowFoldE.inv_sqrt_le hp
  have ef' : errorPrice true*r^2 ≤ (371/100)*r := by
    norm_num only [errorPrice,↓reduceIte]
    nlinarith only [mul_le_mul_of_nonneg_right rmax hr]
  have ee' : errorPrice false*r^2 ≤ (24/100)*r := by
    norm_num only [errorPrice,Bool.false_eq_true,↓reduceIte]
    nlinarith only [mul_le_mul_of_nonneg_right rmax hr]
  have hF : |cov PF f g-F| ≤ ((371/100)*r)*a*b' :=
    (cov_error hp h3 W hb h4 true PF pf f g).trans (mul_le_mul_of_nonneg_right
       (mul_le_mul_of_nonneg_right ef' (FiveType.nrm_nonneg η f)) (FiveType.nrm_nonneg η g))
  have err (u : Flat p→ℝ) : |cov PE u u-kf η (sk p false) (cen η u) (cen η u)|≤
      ((24/100)*r)*nrm η u^2 := (cov_error hp h3 W hb h4 false PE pe u u).trans ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ee' (FiveType.nrm_nonneg η u)) (FiveType.nrm_nonneg η u)).trans_eq (by ring))
  have norm := matching_norm hp W hb PE pe
  have hA : A≤a := RowsA.nrm_cen_le η f
  have hB : B≤b' := RowsA.nrm_cen_le η g
  have hss : A^2+B^2≤a^2+b'^2 :=
    add_le_add (pow_le_pow_left₀ (FiveType.nrm_nonneg _ _) hA 2) (pow_le_pow_left₀ (FiveType.nrm_nonneg _ _) hB 2)
  have hss' : a^2+b'^2≤(1001/1000*N f)^2+(1001/1000*N g)^2 :=
    add_le_add (pow_le_pow_left₀ (FiveType.nrm_nonneg _ _) (norm f) 2) (pow_le_pow_left₀ (FiveType.nrm_nonneg _ _) (norm g) 2)
  have tJ : |E1|+|E2|+2*|F|≤(23*r)*(A^2+B^2) :=
    (reference_stars hp h3 W hb).2 (cen η f) (cen η g) (expect_cen _ _) (expect_cen _ _)
  have e1 : -((24/100)*r)*a^2≤cov PE f f-E1 := by simpa only [neg_mul] using (abs_le.mp (err f)).1
  have e2 : -((24/100)*r)*b'^2≤cov PE g g-E2 := by simpa only [neg_mul] using (abs_le.mp (err g)).1
  have ef := (abs_le.mp hF).1
  have u := mul_le_mul_of_nonneg_left hss (show 0≤23*r by positivity)
  have v := mul_le_mul_of_nonneg_left hss' (show 0≤(2695/100)*r by positivity)
  nlinarith only [e1,e2,ef,tJ,u,v,neg_abs_le E1,neg_abs_le E2,neg_abs_le F,
    mul_nonneg hr (sq_nonneg (a-b')),mul_nonneg hr (add_nonneg (sq_nonneg (N f)) (sq_nonneg (N g)))]

end Sarkozy.RecordInduction.UpperPrime.JointRows.Twin.Joint
