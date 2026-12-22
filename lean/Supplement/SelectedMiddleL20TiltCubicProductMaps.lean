module

public import Supplement.SelectedMiddleL20TiltCubicProductRange
public import Supplement.SelectedMiddleCoherentPhysicalSlices
public import Supplement.SelectedMiddleCoherentRawE

/-! Physical star product maps on the full individual-tilt range. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.LinearChamber.ProductRange
open Finset Sarkozy.L20Cap Sarkozy.SpectralC.TwoLabel Sarkozy.SpectralD
open Sarkozy.Cuts Sarkozy.Recentering Sarkozy.PositiveRoots Sarkozy.PositiveRoots.CoherentFrame
open Sarkozy.Labellings Coherent Coherent.Expansion

variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem zCoefficient_abs (hp : 2^30≤p) (S : Finset (Fin 4)) : |zCoefficient p S| ≤ 26/100 := by
  have n : (2^30:ℝ) ≤ p := by exact_mod_cast hp
  have s : (387/100:ℝ)≤Real.sqrt 15 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have r : (p:ℝ)/(p-1)≤1001/1000 := by rw [div_le_iff₀ (show 0<(p:ℝ)-1 by linarith)]; linarith only [n]
  rw [zCoefficient,abs_mul,abs_div,abs_coreSign,abs_of_nonneg (Real.sqrt_nonneg _),abs_of_nonneg (div_nonneg (Nat.cast_nonneg p) (by linarith only [n]))]
  calc _ ≤ 1/Real.sqrt 15*(1001/1000) := mul_le_mul_of_nonneg_left r (by positivity)
       _ ≤ _ := by rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity : (0:ℝ)<Real.sqrt 15)]; linarith

theorem pair_raw (hp : 2^30≤p) (h3 : p%4=3) [Nonempty (PairT (ZMod p))]
    (S : Finset (Fin 2)) (hs : S.Nonempty) (F : ZMod p→ℝ) :
    nrm pairLaw (recOp (fieldLaw p) (pairFeature S) F) ≤ ((1001/1000)*rad p)*nrm (fieldLaw p) F := by
  have h := private_rawStar_map_sq h3 S hs F
  have h₁ : nrm pairLaw (recOp (fieldLaw p) (pairFeature S) F) ≤ privateStarPrice p*nrm (fieldLaw p) F := by
    apply le_of_sq_le_sq _ (mul_nonneg privateStarPrice_nonneg (nrm_nonneg _ _))
    rw [nrm_sq_expect,mul_pow]; exact h
  apply h₁.trans; apply mul_le_mul_of_nonneg_right _ (nrm_nonneg _ _)
  rw [privateStarPrice,rad_sq,Real.sqrt_sq (rad_pos (p:=p)).le]
  apply mul_le_mul_of_nonneg_right _ (rad_pos (p:=p)).le
  apply Real.sqrt_le_iff.mpr; refine ⟨by norm_num,?_⟩
  have n : (2^30:ℝ)≤p := by exact_mod_cast hp
  rw [div_le_iff₀ (show 0<(p:ℝ)-1 by linarith only [n])]
  linarith only [n]

theorem evalStar_core (hp : 2^30≤p) (h3 : p%4=3) [Nonempty (CoreT (ZMod p))]
    (S : Finset (Fin 4)) (i j : Fin 4) (hj : j∈S) (hji : j≠i) (F : ZMod p×ZMod p→ℝ) :
    nrm coreLaw (fun C : CoreT (ZMod p) => evalStar S i F C.val) ≤
      ((41/10)*rad p)*nrm ((fieldLaw p).product (fieldLaw p)) F := by
  apply nrm_le_of_sq_le _ _ (by positivity [rad_pos (p:=p)])
  rw [nrm_sq_expect]
  apply (coreLaw_cube_comparison h3 (by omega) (fun x => evalStar S i F x^2) (fun _ => sq_nonneg _)).trans
  have d := core_density (p:=p) (by omega)
  have h := mul_le_mul_of_nonneg_left (evalStar_cube (by omega) S i j hj hji F) (coreCubeDensity_pos (by omega : 7<p)).le
  apply h.trans; rw [rad_sq,mul_pow,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  linarith only [d]

theorem evalStar_pair (hp : 2^30≤p) [Nonempty (PairT (ZMod p))] (S : Finset (Fin 2))
    (i j : Fin 2) (hj : j∈S) (hji : j≠i) (F : ZMod p×ZMod p→ℝ) :
    nrm pairLaw (fun b : PairT (ZMod p) => evalStar S i F ![b.val.1,b.val.2]) ≤
      ((1001/1000)*rad p)*nrm ((fieldLaw p).product (fieldLaw p)) F := by
  apply nrm_le_of_sq_le _ _ (by positivity [rad_pos (p:=p)])
  rw [nrm_sq_expect]
  apply (pairLaw_le_privateCube (fun x => evalStar S i F x^2) (fun _ => sq_nonneg _)).trans
  have n : (2^30:ℝ) ≤ p := by exact_mod_cast hp
  have d : (p:ℝ)/(p-1) ≤ (1001/1000)^2 := by rw [div_le_iff₀ (show 0<(p:ℝ)-1 by linarith)]; linarith only [n]
  have h := mul_le_mul_of_nonneg_left (evalStar_cube (by omega) S i j hj hji F)
    (show 0≤(p:ℝ)/(p-1) from div_nonneg (Nat.cast_nonneg p) (by linarith only [n]))
  apply h.trans; rw [rad_sq,mul_pow,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right d (sq_nonneg _)) (sq_nonneg _)

theorem pair_free (hp : 2^30≤p) [Nonempty (PairT (ZMod p))] (S : Finset (Fin 2)) (hs : 2≤S.card)
    (F : ZMod p×ZMod p→ℝ) :
    nrm pairLaw (twoMap (pairFeature S) pairVKernel F) ≤ (3*rad p)*nrm ((fieldLaw p).product (fieldLaw p)) F := by
  let π := fieldLaw p
  let A := fun i (b : PairT (ZMod p)) => evalStar S i (centerRight π F) (pairCoords b)
  have eq (b : PairT (ZMod p)) : twoMap (pairFeature S) pairVKernel F b=(Real.sqrt 2)⁻¹*(A 0 b+A 1 b) := by
    change (π.product π).expect (fun q => pairFeature S b q.1*pairVKernel b q.2*F q)=_
    rw [FiniteLaw.expect_product]
    have e (z : ZMod p) : π.expect (fun t => pairFeature S b z*pairVKernel b t*F (z,t))=
        (Real.sqrt 2)⁻¹*(pairFeature S b z*centerRight π F (z,b.val.1)+pairFeature S b z*centerRight π F (z,b.val.2)) := by
      simp only [mul_assoc,FiniteLaw.expect_const_mul]
      change pairFeature S b z*recOp π pairVKernel (fun t => F (z,t)) b=_
      rw [pairV_action]; dsimp only [centerRight,meanRight]; ring
    simp only [e,FiniteLaw.expect_const_mul,FiniteLaw.expect_add]; rfl
  have H (i : Fin 2) : nrm pairLaw (A i) ≤ ((1001/1000)*rad p)*nrm (π.product π) F := by
    obtain ⟨j,hj,hji⟩ := S.exists_mem_ne hs i
    apply (evalStar_pair hp S i j hj hji _).trans
    exact mul_le_mul_of_nonneg_left (centerRight_norm π π F) (by positivity [rad_pos (p:=p)])
  have ci : (Real.sqrt 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by norm_num)
  rw [funext eq,nrm_smul,abs_of_nonneg (by positivity : (0:ℝ)≤(Real.sqrt 2)⁻¹)]
  apply (mul_le_mul (le_refl _) ((nrm_add_le _ _ _).trans (add_le_add (H 0) (H 1))) (nrm_nonneg _ _) (by positivity)).trans
  apply (mul_le_of_le_one_left (by positivity [rad_pos (p:=p),nrm_nonneg (π.product π) F]) ci).trans
  change _ ≤ _*nrm (π.product π) F
  nlinarith only [mul_nonneg (rad_pos (p:=p)).le (nrm_nonneg (π.product π) F)]

theorem rawW_bound (hp : 2^30≤p) (h3 : p%4=3) [Nonempty (CoreT (ZMod p))]
    (S : Finset (Fin 4)) (hS : 2≤S.card) (F : ZMod p×ZMod p→ℝ) :
    nrm coreLaw (rawW S F) ≤ (9*rad p)*nrm ((fieldLaw p).product (fieldLaw p)) F := by
  let π := fieldLaw p
  let a := fun i (C : CoreT (ZMod p)) => evalStar S i (centerRight π F) C.val
  have A (i : Fin 4) : nrm coreLaw (a i)≤ ((41/10)*rad p)*nrm (π.product π) F := by
    obtain ⟨j,hj,hji⟩ := S.exists_mem_ne hS i
    apply (evalStar_core hp h3 S i j hj hji _).trans
    exact mul_le_mul_of_nonneg_left (centerRight_norm π π F) (by positivity [rad_pos (p:=p)])
  rw [show rawW S F=fun C => (1/2:ℝ)*∑ i,a i C from funext (rawW_eval S F),nrm_smul,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  apply (mul_le_mul_of_nonneg_left ((nrm_sum_le coreLaw univ a).trans (sum_le_sum (fun i _ => A i))) (by norm_num)).trans
  simp only [sum_const,card_fin,nsmul_eq_mul]
  change _ ≤ _*nrm (π.product π) F
  nlinarith only [mul_nonneg (rad_pos (p:=p)).le (nrm_nonneg (π.product π) F)]

private theorem literal_exception (S : Finset (Fin 4)) (F : ZMod p×ZMod p→ℝ) :
    let π := fieldLaw p
    rad p*coreZExceptional S (both π π F)=zCoefficient p S*literalMean F-
      (zCoefficient p S*rad p)*(π.product π).expect F := by
  intro π
  change rad p*((sig S/Real.sqrt 15)*((π.expect (fun z => both π π F (z,z)))/Real.sqrt ((p:ℝ)-1))*((p:ℝ)/Real.sqrt (p-1)))=_
  rw [diagonal_both]
  have pp : (1:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have s := Real.sq_sqrt (show 0≤(p:ℝ)-1 by linarith)
  have ss : Real.sqrt ((p:ℝ)-1)≠0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  dsimp only [literalMean,zCoefficient,π]
  field_simp [ss,ne_of_gt (sub_pos.mpr pp)]
  ring_nf at s ⊢
  rw [s]
  ring

theorem rawZ_residual (hp : 2^30≤p) (h3 : p%4=3) (w : WeilBound (ZMod p)) (four : Target.FourCycle)
    [Nonempty (CoreT (ZMod p))] (S : Finset (Fin 4)) (hS : 2≤S.card) (F : ZMod p×ZMod p→ℝ) :
    nrm coreLaw (fun C => rawZ S F C-zCoefficient p S*literalMean F) ≤
      (25*rad p)*nrm ((fieldLaw p).product (fieldLaw p)) F := by
  let π := fieldLaw p
  let μ := π.product π
  let B := both π π F
  let V := fun C : CoreT (ZMod p) => coreZKernel C.val
  let m := meanLeft π (centerRight π F)
  let g := fun C : CoreT (ZMod p) => Sarkozy.SpectralC.starMean S C.val
  have hr := (rad_pos (p:=p)).le
  have H := coreZProduct_physical_bound w four h3 (show 2^30≤p by omega) S hS B (both_row π π F) (both_col π π F)
  let E := fun C : CoreT (ZMod p) => μ.expect (fun z => (coreFeature S C z.1/rad p)*V C z.2*B z)-coreZExceptional S B
  have h₁ : nrm coreLaw E ≤ 22*nrm μ F := H.trans (mul_le_mul_of_nonneg_left (both_norm π π F) (by norm_num))
  have hm := (meanLeft_norm π π (centerRight π F)).trans (centerRight_norm π π F)
  have gv (C : CoreT (ZMod p)) : |g C| ≤ (201/100)*rad p :=
    core_starMean_le_cap w (by omega) (card_pos.mp (by omega : 0<S.card)) C
  have h₂ := (nrm_mul_le coreLaw g (recOp π V m) (by positivity : 0≤(201/100)*rad p) gv).trans
    (mul_le_mul_of_nonneg_left ((coreZKernel_norm_full w h3 (by omega) m).trans
      (mul_le_mul_of_nonneg_left hm (by norm_num))) (by positivity))
  have h₃ : |(zCoefficient p S*rad p)*μ.expect F| ≤ ((26/100)*rad p)*nrm μ F := by
    rw [abs_mul,abs_mul,abs_of_nonneg hr]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (zCoefficient_abs hp S) hr) (Cuts.abs_expect_le_nrm μ F)
      (abs_nonneg _) (by positivity)
  have e (C : CoreT (ZMod p)) : rawZ S F C-zCoefficient p S*literalMean F=
      rad p*E C+g C*recOp π V m C+(-(zCoefficient p S*rad p)*μ.expect F) := by
    have r : rad p*μ.expect (fun z => (coreFeature S C z.1/rad p)*V C z.2*B z)=rawZ S B C := by
      rw [←FiniteLaw.expect_const_mul]; apply μ.expect_congr; intro z
      dsimp only [V]; field_simp [(rad_pos (p:=p)).ne']
    rw [rawZ_split S F C]
    dsimp only [E]; rw [mul_sub,r]
    have h := literal_exception S F
    change rad p*coreZExceptional S B=_ at h
    change rawZ S B C+g C*recOp π V m C-_=_
    rw [h]; ring
  simp_rw [e]
  apply (nrm_add_le _ _ _).trans
  apply (add_le_add (nrm_add_le _ _ _) le_rfl).trans
  have cn (v : ℝ) : nrm coreLaw (fun _ : CoreT (ZMod p) => v)=|v| := by
    simp only [nrm,ip,FiniteLaw.expect_const,←sq,Real.sqrt_sq_eq_abs]
  rw [nrm_smul,abs_of_nonneg hr,cn]
  simp only [neg_mul,abs_neg]
  apply (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₁ hr) h₂) h₃).trans
  change _ ≤ _*nrm μ F
  nlinarith only [mul_nonneg hr (nrm_nonneg μ F)]

theorem rawE_residual (hp : 2^30≤p) (h3 : p%4=3) (four : Target.FourCycle)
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
    have sr : Real.sqrt ((p:ℝ)/(p-1))≤1001/1000 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith only [private_density (p:=p) (by omega)]⟩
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
  have small : rad p≤1/32768 := r_upper hp
  field_simp [r.ne']
  change  (201*nrm μ F+rad p*100*nrm μ F*(1+1))*1000+rad p*100*nrm μ F*1001 ≤ 100*nrm μ F*1000*4
  nlinarith only [hn,mul_le_mul_of_nonneg_right small hn]

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.LinearChamber.ProductRange
