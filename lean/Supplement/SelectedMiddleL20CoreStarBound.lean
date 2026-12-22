module

public import Supplement.SelectedMiddleL20CoreStarExpansion

/-! Sharp 4r bound for all 17 core-pin stars. The proof uses the exact
input variances and the orthogonality of the eight output supports, and
keeps both auxiliary constant components. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Protected.CorePin.Stars
open Finset Sarkozy.Cuts Sarkozy.Recentering Sarkozy.L20Cap Sarkozy.SpectralC.TwoLabel
open Sarkozy.PositiveRoots.CoherentFrame

variable {p : ℕ} [Fact p.Prime]

private theorem prices {r H Z m a b c D F : ℝ}
    (hH : H^2≤2*(a^2+b^2)) (hZ : Z^2+m^2≤r^2*D^2) (hF : F^2=c^2+a^2+b^2+D^2) :
    (3*m)^2+3*(r*H+Z)^2+4*(r^2*(H^2+(2*c)^2))≤(4*r)^2*F^2 := by
  calc
    _ ≤ 9*m^2+8*r^2*H^2+12*Z^2+16*r^2*c^2 := by nlinarith only [sq_nonneg (r*H-3*Z)]
    _ ≤ 16*r^2*(a^2+b^2)+16*(Z^2+m^2)+16*r^2*c^2 := by
      nlinarith only [mul_le_mul_of_nonneg_left hH (sq_nonneg r),sq_nonneg Z,sq_nonneg m]
    _ ≤ (4*r)^2*F^2 := by rw [hF]; nlinarith only [hZ]

/-- The actual 17 signed star masks together have norm at most 4/√p on
the full independent 3-by-2 space, including constant test functions. -/
theorem cube_bound (h3 : p%4=3) (i : Fin 4) (f : ZMod p×ZMod p→ℝ) :
    nrm (cube p (Fin 3)) (starAction i f) ≤ 4*r p*nrm ((fieldLaw p).product (fieldLaw p)) f := by
  let μ := fieldLaw p
  let c := Input.avg μ f
  let m := meanTwo f
  let H := nrm μ (merged f)
  let Z := nrm μ (centeredTwo f)
  let A := nrm μ (Input.left μ f)
  let B := nrm μ (Input.right μ f)
  let D := nrm (μ.product μ) (Input.high μ f)
  have r0 : 0≤r p := Real.sqrt_nonneg _
  have hsing (j : Fin 3) : μ.expect (singleton i j f)=0 := by
    unfold singleton
    rw [FiniteLaw.expect_add,FiniteLaw.expect_const_mul,one_mean h3,centeredTwo,expect_center,mul_zero,add_zero]
  have hZ : Z^2+m^2≤r p^2*D^2 := by
    have h := pow_le_pow_left₀ (nrm_nonneg _ _) (two_norm h3 f) 2
    rw [mul_pow] at h
    apply le_trans _ h
    change nrm μ (fun x => two f x-μ.expect (two f))^2+(μ.expect (two f))^2≤nrm μ (two f)^2
    rw [nrm_sq_expect,nrm_sq_expect,FiniteLaw.expect_sq_sub_mean]; exact le_of_eq (sub_add_cancel _ _)
  have hsingle (j : Fin 3) : nrm μ (singleton i j f)^2 ≤ (r p*H+Z)^2 := by
    apply pow_le_pow_left₀ (nrm_nonneg _ _)
    apply (nrm_add_le μ _ _).trans
    apply add_le_add _ (le_refl Z)
    rw [nrm_smul]
    have he (k : Fin 4) : |sgn k|=1 := by fin_cases k <;> norm_num [sgn]
    rw [he,one_mul]; exact one_norm h3 _
  have hshift : nrm μ (shifted f)^2=H^2+(2*c)^2 := by
    rw [shifted_eq]
    exact Input.shifted_energy μ (merged f) (Input.merged_mean μ f) (2*c)
  have hhigh (S : Higher) :
      nrm (cube p (Fin 3)) (fun x => coeff i S.val*rawStarMap S.val (shifted f) x)^2 ≤ r p^2*(H^2+(2*c)^2) := by
    rw [nrm_smul,coeff_abs,one_mul,←hshift,r_sq,nrm_sq_expect,nrm_sq_expect]
    exact cube_rawStar_sq h3 S.val (card_pos.mp (by have := S.property; omega)) _
  apply nrm_le_of_sq_le _ _ (mul_nonneg (by norm_num) r0)
  rw [funext (expansion h3 i f),output_energy h3 _ _ hsing]
  apply le_trans (add_le_add (add_le_add (le_refl ((3*m)^2)) (sum_le_sum (s:=univ) (fun j _ => hsingle j))) (sum_le_sum (fun S _ => hhigh S)))
  simp only [sum_const,card_univ,Fintype.card_fin,higher_size,nsmul_eq_mul,Nat.cast_ofNat]
  exact prices (Input.merged_energy μ f) hZ (Input.energy μ f)

end Sarkozy.RecordInduction.MiddleRoot.L20.Protected.CorePin.Stars
