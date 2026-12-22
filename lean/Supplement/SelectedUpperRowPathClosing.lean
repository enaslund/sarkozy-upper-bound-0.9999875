module

public import Supplement.SelectedUpperRowPathRestricted
public import Supplement.SelectedUpperRowReservedFoldPhysical

/-! Close the two reserved fold-field prices from the injective reference
star and its quadratic-order covariance approximation. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.ReservedFold.Path
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.JointRows Sarkozy.Labellings
variable {p : ℕ} [Fact p.Prime]

theorem closing (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b : Y p)
    (PE PF : FiniteLaw (Y p×Y p))
    (approx : ∀ (s : Bool) (f g : Y p→ℝ),
      let η := ref hp h3 W b
      |cov (if s then PF else PE) f g-kf η (sk p s) (cen η f) (cen η g)|≤
        (100000*(√(p:ℝ))⁻¹^2)*nrm η f*nrm η g)
    (norm : ∀ f, nrm (ref hp h3 W b) f≤(1001/1000)*nrm (Thin.left PE) f) (f g : Y p→ℝ) :
    let r := (√(p:ℝ))⁻¹
    let N := nrm (Thin.left PE)
    |cov PF f g|≤(41/10)*r*N f*N g ∧
    -((49/10)*r)*(N f^2+N g^2)≤cov PE f f+cov PE g g+2*cov PF f g := by
  intro r N
  let η := ref hp h3 W b
  let a := nrm η f
  let b' := nrm η g
  let A := nrm η (cen η f)
  let B := nrm η (cen η g)
  let E1 := kf η (sk p false) (cen η f) (cen η f)
  let E2 := kf η (sk p false) (cen η g) (cen η g)
  let F := kf η (sk p true) (cen η f) (cen η g)
  have hr : 0≤r := by dsimp only [r]; positivity
  have hr2 : 100000*r^2 ≤ (1/100)*r := by
    nlinarith only [mul_le_mul_of_nonneg_right (show r≤1/10000000 from RowFoldE.inv_sqrt_le hp) hr]
  have hF : |cov PF f g-F| ≤ ((1/100)*r)*a*b' :=
    (approx true f g).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hr2 (FiveType.nrm_nonneg η f)) (FiveType.nrm_nonneg η g))
  have err (u : Y p→ℝ) : |cov PE u u-kf η (sk p false) (cen η u) (cen η u)|≤
      ((1/100)*r)*nrm η u^2 := (approx false u u).trans ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hr2 (FiveType.nrm_nonneg η u)) (FiveType.nrm_nonneg η u)).trans_eq (by ring))
  have hA : A≤a := RowsA.nrm_cen_le η f
  have hB : B≤b' := RowsA.nrm_cen_le η g
  have hab : A*B≤a*b' := mul_le_mul hA hB (FiveType.nrm_nonneg _ _) (FiveType.nrm_nonneg _ _)
  have hab' : a*b'≤(1001/1000*N f)*(1001/1000*N g) :=
    mul_le_mul (norm f) (norm g) (FiveType.nrm_nonneg _ _) (by apply mul_nonneg (by norm_num) (FiveType.nrm_nonneg _ _))
  have hss : A^2+B^2≤a^2+b'^2 :=
    add_le_add (pow_le_pow_left₀ (FiveType.nrm_nonneg _ _) hA 2) (pow_le_pow_left₀ (FiveType.nrm_nonneg _ _) hB 2)
  have hss' : a^2+b'^2≤(1001/1000*N f)^2+(1001/1000*N g)^2 :=
    add_le_add (pow_le_pow_left₀ (FiveType.nrm_nonneg _ _) (norm f) 2) (pow_le_pow_left₀ (FiveType.nrm_nonneg _ _) (norm g) 2)
  obtain ⟨hstar,hjoint⟩ := reference_stars hp h3 W b
  have tF : |F|≤((401/100)*r)*A*B := hstar true (cen η f) (cen η g) (expect_cen _ _) (expect_cen _ _)
  have tJ : |E1|+|E2|+2*|F|≤((482/100)*r)*(A^2+B^2) :=
    hjoint (cen η f) (cen η g) (expect_cen _ _) (expect_cen _ _)
  constructor
  · have h : |cov PF f g|≤|cov PF f g-F|+|F| := by simpa only [sub_zero] using (abs_sub_le (cov PF f g) F 0)
    have u := mul_le_mul_of_nonneg_left hab (show 0≤(401/100)*r by positivity)
    have v := mul_le_mul_of_nonneg_left hab' (show 0≤(402/100)*r by positivity)
    nlinarith only [h,hF,tF,u,v,mul_nonneg (mul_nonneg hr (FiveType.nrm_nonneg (Thin.left PE) f)) (FiveType.nrm_nonneg (Thin.left PE) g)]
  · have e1 : -((1/100)*r)*a^2≤cov PE f f-E1 := by simpa only [neg_mul] using (abs_le.mp (err f)).1
    have e2 : -((1/100)*r)*b'^2≤cov PE g g-E2 := by simpa only [neg_mul] using (abs_le.mp (err g)).1
    have ef := (abs_le.mp hF).1
    have u := mul_le_mul_of_nonneg_left hss (show 0≤(482/100)*r by positivity)
    have v := mul_le_mul_of_nonneg_left hss' (show 0≤(484/100)*r by positivity)
    nlinarith only [e1,e2,ef,tJ,u,v,neg_abs_le E1,neg_abs_le E2,neg_abs_le F,
      mul_nonneg hr (sq_nonneg (a-b')),mul_nonneg hr (add_nonneg (sq_nonneg (N f)) (sq_nonneg (N g)))]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem price_gates : ∀ k : Fin 310,
    41/10≤((entry k).prices false .F).cF ∧ 49/10≤((entry k).prices false .F).joint := by decide +kernel

end Sarkozy.RecordInduction.UpperPrime.JointRows.ReservedFold.Path
