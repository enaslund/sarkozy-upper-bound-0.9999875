module

public import Supplement.SelectedMiddleCoherentLiteralDiagonal
public import Sarkozy.PositiveRoots.CoherentProductMaps

/-! For two marked private coordinates the E product has a single literal
diagonal of coefficient one. The distinct output pair kills the two
repeated-coordinate holes; the auxiliary off-diagonal uses FourCycle. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent.Expansion
open Finset Sarkozy.Cuts Sarkozy.Recentering Sarkozy.PositiveRoots Sarkozy.L20Cap Sarkozy.Labellings
open Sarkozy.SpectralC.TwoLabel Sarkozy.PositiveRoots.CoherentFrame
variable {p : ℕ} [Fact p.Prime]
noncomputable def rawE (S : Finset (Fin 2)) (F : ZMod p×ZMod p→ℝ) (b : PairT (ZMod p)) :=
  ((fieldLaw p).product (fieldLaw p)).expect (fun z => pairFeature S b z.1*pairEKernel b z.2*F z)

noncomputable def diagonalVector (F : ZMod p×ZMod p→ℝ) (z : ZMod p) := rad p*F (z,z)

theorem diagonalVector_norm (F : ZMod p×ZMod p→ℝ) : nrm (fieldLaw p) (diagonalVector F) ≤ nrm ((fieldLaw p).product (fieldLaw p)) F := by
  apply le_of_sq_le_sq _ (nrm_nonneg _ _); simp only [nrm_sq_expect,diagonalVector,mul_pow,←rad_sq,FiniteLaw.expect_product]
  apply (fieldLaw p).expect_mono; intro z
  rw [←field_indicator z (fun s => F (z,s)^2)]
  apply (fieldLaw p).expect_mono; intro s; split <;> simp only [le_rfl,sq_nonneg]

theorem double_feature (b : PairT (ZMod p)) (z : ZMod p) :
    pairFeature univ b z=chi (z-b.val.1)*chi (z-b.val.2) := by
  simp only [pairFeature,Sarkozy.SpectralD.StarMatrix.psi,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one]; rfl

theorem double_square (b : PairT (ZMod p)) (z : ZMod p) :
    pairFeature univ b z^2=1-(if b.val.1=z then 1 else 0)-(if b.val.2=z then 1 else 0) := by
  rw [double_feature,mul_pow]
  by_cases a : b.val.1=z <;> by_cases d : b.val.2=z
  · exact (b.property (a.trans d.symm)).elim
  · rw [ite_eq_left a,ite_eq_right d,←a,sub_self,chi_zero]; ring
  · rw [ite_eq_right a,ite_eq_left d,←d,sub_self,chi_zero]; ring
  · rw [chi_sq_of_ne (sub_ne_zero.mpr (Ne.symm a)),chi_sq_of_ne (sub_ne_zero.mpr (Ne.symm d)),ite_eq_right a,ite_eq_right d]; ring

noncomputable def pairOff (b : PairT (ZMod p)) := Sarkozy.SpectralC.TwoLabel.offdiagFeature (univ : Finset (Fin 2)) univ ![b.val.1,b.val.2]

theorem rawE_decomp (h3 : p%4=3) (F : ZMod p×ZMod p→ℝ) (b : PairT (ZMod p)) :
    let π := fieldLaw p
    rawE univ F b-literalMean F=
      (rad p)⁻¹*recOp (π.product π) pairOff F b-
      (p:ℝ)⁻¹*(diagonalVector F b.val.1+diagonalVector F b.val.2)+
      rad p*recOp π (pairFeature univ) (meanRight π F) b := by
  intro π
  let W := pairFeature (p:=p) univ b
  let D := diagonalVector F
  have ev (t : ZMod p) : pairEKernel b t=(W t+(p:ℝ)⁻¹)/rad p := by
    rw [pairEKernel,show W t=chi (t-b.val.1)*chi (t-b.val.2) from double_feature b t,
      chi_sub_comm (JointRows.PaleyGauss.chi_neg_one h3) b.val.1,chi_sub_comm (JointRows.PaleyGauss.chi_neg_one h3) b.val.2,neg_mul_neg]
    rfl
  have etc (z t : ZMod p) : W z*pairEKernel b t*F (z,t)=
      (rad p)⁻¹*(pairOff b (z,t)*F (z,t))+
      (rad p)⁻¹*(if z=t then W z^2*F (z,t) else 0)+rad p*(W z*F (z,t)) := by
    rw [ev,rad_sq]; dsimp only [pairOff,Sarkozy.SpectralC.TwoLabel.offdiagFeature]
    by_cases hz : z=t
    · subst t; simp only [ite_true,zero_mul,mul_zero,zero_add]
      field_simp [(rad_pos (p:=p)).ne']
    · simp only [ite_eq_right hz,mul_zero,add_zero]
      change W z*((W t+rad p^2)/rad p)*F (z,t)=(rad p)⁻¹*(W z*W t*F (z,t))+rad p*(W z*F (z,t))
      field_simp [(rad_pos (p:=p)).ne']
  have ee : rawE univ F b=(rad p)⁻¹*recOp (π.product π) pairOff F b+
      π.expect (fun z => W z^2*D z)+rad p*recOp π (pairFeature univ) (meanRight π F) b := by
    simp only [rawE,recOp,FiniteLaw.expect_product,meanRight,←FiniteLaw.expect_const_mul]
    change π.expect (fun z => π.expect (fun t => W z*pairEKernel b t*F (z,t)))=_
    simp only [etc,FiniteLaw.expect_add,FiniteLaw.expect_const_mul]
    congr 1
    congr 1
    rw [←FiniteLaw.expect_const_mul]
    apply π.expect_congr; intro z; dsimp only [D,diagonalVector,π]
    rw [field_indicator,rad_sq]; field_simp [(rad_pos (p:=p)).ne']
  have de (z : ZMod p) : W z^2*D z=D z-(if b.val.1=z then D z else 0)-(if b.val.2=z then D z else 0) := by
    rw [show W z^2=_ from double_square b z]; split <;> split <;> ring
  rw [ee]; simp only [de,FiniteLaw.expect_sub]
  have hD : π.expect D=literalMean F := π.expect_const_mul _ _
  rw [hD]
  simp only [π,field_indicator,D]; ring

theorem rawE_residual (hp : 2^45≤p) (h3 : p%4=3) (four : Target.FourCycle)
    [Nonempty (PairT (ZMod p))] (F : ZMod p×ZMod p→ℝ) :
    nrm pairLaw (fun b => rawE univ F b-literalMean F) ≤ (4*rad p)*nrm ((fieldLaw p).product (fieldLaw p)) F := by
  let π := fieldLaw p
  let μ := π.product π
  let D := diagonalVector F
  have r := rad_pos (p:=p)
  have hP := private_product_map_sq four (show p≠2 by omega) (univ : Finset (Fin 2)) univ univ_nonempty univ_nonempty (by decide) F
  have pp : privateProductPrice p (univ : Finset (Fin 2)) univ ≤ (201/100)*(p:ℝ)⁻¹ := by
    simp only [privateProductPrice,productFactor,ite_true]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have sr : Real.sqrt ((p:ℝ)/(p-1))≤1001/1000 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith only [private_density_small_40 (p:=p) (by omega)]⟩
    linarith only [sr]
  have A : nrm pairLaw (recOp μ pairOff F) ≤ ((201/100)*(p:ℝ)⁻¹)*nrm μ F := by
    refine (nrm_le_of_sq_le pairLaw μ (privateProductPrice_nonneg _ _) ?_).trans (mul_le_mul_of_nonneg_right pp (nrm_nonneg _ _))
    rw [nrm_sq_expect]; exact hP
  have B1 : nrm pairLaw (fun b : PairT (ZMod p) => D b.val.1)=nrm π D := by
    exact congrArg Real.sqrt (pair_fst_expect (fun z => D z*D z))
  have B2 : nrm pairLaw (fun b : PairT (ZMod p) => D b.val.2)=nrm π D := by
    exact congrArg Real.sqrt (pair_snd_expect (fun z => D z*D z))
  have B := nrm_add_le pairLaw (fun b : PairT (ZMod p) => D b.val.1) (fun b => D b.val.2)
  rw [B1,B2] at B
  have C := pair_raw hp h3 (univ : Finset (Fin 2)) univ_nonempty (meanRight π F)
  have cM : nrm π (meanRight π F) ≤ nrm μ F := by
    apply le_of_sq_le_sq _ (nrm_nonneg _ _); rw [nrm_sq_expect,nrm_sq_expect,FiniteLaw.expect_product]
    exact π.expect_mono (fun z => π.mean_sq_le_second_moment _)
  have C' := C.trans (mul_le_mul_of_nonneg_left cM (by positivity))
  simp_rw [rawE_decomp h3 F]
  apply (nrm_add_le _ _ _).trans
  apply (add_le_add (nrm_sub_le _ _ _) le_rfl).trans
  simp only [nrm_smul,abs_of_nonneg r.le,abs_of_nonneg (inv_nonneg.mpr r.le),abs_of_nonneg (by positivity : 0≤(p:ℝ)⁻¹)]
  apply (add_le_add (add_le_add (mul_le_mul_of_nonneg_left A (inv_nonneg.mpr r.le))
    (mul_le_mul_of_nonneg_left (B.trans (add_le_add (diagonalVector_norm F) (diagonalVector_norm F))) (by positivity))) (mul_le_mul_of_nonneg_left C' r.le)).trans
  rw [rad_sq]; change _ ≤ (4*rad p)*nrm μ F
  have hn := nrm_nonneg μ F
  have small := mul_le_mul_of_nonneg_right (rad_small hp) r.le
  field_simp [r.ne']
  change  (201*nrm μ F+rad p*100*nrm μ F*(1+1))*1000+rad p*100*nrm μ F*1001 ≤ 100*nrm μ F*1000*4
  nlinarith only [hn,mul_le_mul_of_nonneg_right (rad_small hp) hn]

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent.Expansion
