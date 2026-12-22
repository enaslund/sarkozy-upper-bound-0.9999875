module

public import Supplement.SelectedMiddleL20CoreStarInput
public import Supplement.SelectedMiddleL20CorePinRectangle
public import Sarkozy.PositiveRoots.CoherentPrivateCompression
public import Sarkozy.L20Cap.Mass

/-! The two field transforms entering the 17-star core-pin expansion.
The two-label transform annihilates both singleton directions and the
constant on its input, so it is charged only to the interaction term. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Protected.CorePin.Stars
open Finset Sarkozy.Cuts Sarkozy.Recentering Sarkozy.L20Cap Sarkozy.SpectralC.TwoLabel
open Sarkozy.PositiveRoots.CoherentFrame

variable {p : ℕ} [Fact p.Prime]

noncomputable def r (p : ℕ) := Real.sqrt ((p:ℝ)⁻¹)

omit [Fact p.Prime] in
theorem r_sq : r p^2=(p:ℝ)⁻¹ := Real.sq_sqrt (by positivity)

theorem chi_mean (h3 : p%4=3) (z : ZMod p) : (fieldLaw p).expect (fun u => chi (u-z))=0 := by
  rw [fieldLaw,FiniteLaw.expect_uniform,L20Cap.sum_chi_shift (by rw [ZMod.ringChar_zmod_n]; omega),zero_div]

theorem chi_mean_rev (h3 : p%4=3) (z : ZMod p) : (fieldLaw p).expect (fun u => chi (z-u))=0 := by
  have h (u : ZMod p) : chi (z-u)=(-1)*chi (u-z) := by rw [chi_sub_comm (JointRows.PaleyGauss.chi_neg_one h3) z u]; ring
  rw [FiniteLaw.expect_congr _ h,FiniteLaw.expect_const_mul,chi_mean h3,mul_zero]

/-- Singleton edge transform, in the paper's orientation. -/
noncomputable def one (h : ZMod p→ℝ) (z : ZMod p) := (fieldLaw p).expect (fun u => chi (u-z)*h u)

theorem one_mean (h3 : p%4=3) (h : ZMod p→ℝ) : (fieldLaw p).expect (one h)=0 := by
  unfold one; rw [Cuts.expect_comm]; simp only [FiniteLaw.expect_mul_const,chi_mean_rev h3,zero_mul,FiniteLaw.expect_const]

theorem one_norm (h3 : p%4=3) (h : ZMod p→ℝ) : nrm (fieldLaw p) (one h)≤r p*nrm (fieldLaw p) h := by
  apply nrm_le_of_sq_le _ _ (c:=r p) (Real.sqrt_nonneg _)
  rw [nrm_sq_expect,nrm_sq_expect,r_sq]
  exact characterMap_sq (by omega) h

theorem one_remove_const (h3 : p%4=3) (h : ZMod p→ℝ) (c : ℝ) (z : ZMod p) :
    one (fun u => h u+c) z=one h z := by
  unfold one
  simp only [mul_add,FiniteLaw.expect_add,FiniteLaw.expect_mul_const,chi_mean h3,zero_mul,add_zero]

noncomputable def pairChar (ab : ZMod p×ZMod p) (z : ZMod p) := chi (ab.1-z)*chi (ab.2-z)

/-- Two-edge star with a singleton output. -/
noncomputable def two (f : ZMod p×ZMod p→ℝ) := recAdj ((fieldLaw p).product (fieldLaw p)) pairChar f

theorem two_high (h3 : p%4=3) (f : ZMod p×ZMod p→ℝ) : two f=two (Input.high (fieldLaw p) f) := by
  let μ := fieldLaw p
  have hA (z : ZMod p) (h : ZMod p→ℝ) : (μ.product μ).expect (fun P => pairChar P z*h P.1)=0 := by
    have e (P : ZMod p×ZMod p) : pairChar P z*h P.1=(chi (P.1-z)*h P.1)*chi (P.2-z) := by unfold pairChar; ring
    rw [FiniteLaw.expect_congr _ e,FiniteLaw.expect_product_mul μ μ (fun a => chi (a-z)*h a) (fun b => chi (b-z)),chi_mean h3,mul_zero]
  have hB (z : ZMod p) (h : ZMod p→ℝ) : (μ.product μ).expect (fun P => pairChar P z*h P.2)=0 := by
    have e (P : ZMod p×ZMod p) : pairChar P z*h P.2=chi (P.1-z)*(chi (P.2-z)*h P.2) := by unfold pairChar; ring
    rw [FiniteLaw.expect_congr _ e,FiniteLaw.expect_product_mul μ μ (fun a => chi (a-z)) (fun b => chi (b-z)*h b),chi_mean h3,zero_mul]
  funext z
  unfold two recAdj
  simp only [Input.high,mul_sub,FiniteLaw.expect_sub]
  rw [hA z _,hB z _,hA z (fun _ => Input.avg μ f)]; ring

theorem prod_cube (h : ZMod p×ZMod p→ℝ) :
    ((fieldLaw p).product (fieldLaw p)).expect h=(cube p (Fin 2)).expect (fun x => h (x 0,x 1)) := by
  rw [FiniteLaw.expect_product,show (cube p (Fin 2)).expect _=_ from privateCube_expect (fun x => h (x 0,x 1))]
  simp only [fieldLaw,FiniteLaw.expect_uniform,ZMod.card,←sum_div,Matrix.cons_val_zero,Matrix.cons_val_one]; ring

theorem two_norm (h3 : p%4=3) (f : ZMod p×ZMod p→ℝ) :
    nrm (fieldLaw p) (two f)≤r p*nrm ((fieldLaw p).product (fieldLaw p)) (Input.high (fieldLaw p) f) := by
  rw [two_high h3]
  apply nrm_recAdj_le _ _ _ (Real.sqrt_nonneg _)
  intro h
  apply nrm_le_of_sq_le _ _ (c:=r p) (Real.sqrt_nonneg _)
  rw [r_sq,nrm_sq_expect,nrm_sq_expect,prod_cube]
  have eq (x : Fin 2→ZMod p) : recOp (fieldLaw p) pairChar h (x 0,x 1)=
      rawStarMap (univ : Finset (Fin 2)) h x := by
    unfold recOp rawStarMap Sarkozy.SpectralD.StarMatrix.psi pairChar
    apply FiniteLaw.expect_congr; intro z
    simp only [Fin.prod_univ_two]
    change chi (x 0-z)*chi (x 1-z)*h z=chi (z-x 0)*chi (z-x 1)*h z
    rw [chi_sub_comm (JointRows.PaleyGauss.chi_neg_one h3) (x 0) z,chi_sub_comm (JointRows.PaleyGauss.chi_neg_one h3) (x 1) z]; ring
  simp_rw [eq]
  exact cube_rawStar_sq h3 univ univ_nonempty h

end Sarkozy.RecordInduction.MiddleRoot.L20.Protected.CorePin.Stars
