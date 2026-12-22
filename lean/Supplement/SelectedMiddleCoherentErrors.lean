module

public import Supplement.SelectedMiddleCoherentPhysicalLinear
public import Sarkozy.PositiveRoots.CoherentCovarianceActual
public import Sarkozy.PositiveRoots.CoherentMeanNumerics
public import Sarkozy.PartV.CoherentChamberOperator

/-! The coherent quadratic covariance and weighted injectivity deletion on
the very same chamber law used by the selected spectral record. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent
open Finset Sarkozy.Cuts Sarkozy.L20Cap Sarkozy.Recentering Sarkozy.PositiveRoots Sarkozy.Labellings
open Sarkozy.PartV Sarkozy.PartV.CoherentDictionary Sarkozy.PositiveRoots.CoherentFrame
variable {p : ℕ} [Fact p.Prime]

noncomputable abbrev t : ℝ := 67/40
noncomputable abbrev eta : ℝ := 1/100
noncomputable abbrev sigma : ℝ := 13/75
noncomputable abbrev mainMass : ℝ := 1+eta+t^2*sigma
noncomputable def W (x y : Full p) := eta+(1+t*H x y)^2
noncomputable def covK (x y : Full p) := Ksoft x y*(H x y^2-sigma)
noncomputable def weightedColl (x y : Full p) := collK x y*W x y

theorem H_sym (x y : Full p) : H x y=H y x := by
  unfold H
  rw [chamberConfiguration_swap (labels y) (labels x),coherentScore_g6 p dictionary39 dictionary39_invariant 5]

theorem W_sym (x y : Full p) : W x y=W y x := by unfold W; rw [H_sym x y]

theorem coll_sym (x y : Full p) : collK x y=collK y x := by
  unfold collK
  by_cases h : Disj x y
  · simp only [h,Disj_symm h,ite_true]
  · have hy : ¬Disj y x := fun e => h (Disj_symm e)
    simp only [h,hy,ite_false,Ksoft]; ring

theorem coll_price (hp : 2^45 ≤ p) :
    chamberCollisionPrice p (67/40) (1/100) ≤ 60000*(p:ℝ)⁻¹ := by
  have rs := rad_small hp
  have hh : 1 ≤ Real.sqrt (p:ℝ) := (Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)).mpr (by exact_mod_cast (show 1^2 ≤ p by omega))
  have hS := Real.sq_sqrt (Nat.cast_nonneg p)
  have hp0 : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  have R : (0:ℝ) ≤ rad p := (rad_pos (p:=p)).le
  have pbig : (10000000000:ℝ) ≤ p := by exact_mod_cast (show 10000000000 ≤ p by omega)
  have d := D_bound (show 2^24 ≤ p by omega)
  have regular : eta+(1+t*(14+rad p))^2 ≤ 600 := by
    have h := pow_le_pow_left₀ (show 0 ≤ 1+t*(14+rad p) by positivity)
      (show 1+t*(14+rad p) ≤ (1+t*(14+1/5000000)) by linarith only [rs]) 2
    norm_num [t,eta] at h ⊢
    linarith only [h]
  have exceptional : eta+(1+t*(13/5*Real.sqrt p))^2 ≤ 40*(p:ℝ) := by
    have h := pow_le_pow_left₀ (show 0 ≤ 1+t*(13/5*Real.sqrt p) by positivity)
      (show 1+t*(13/5*Real.sqrt p) ≤ 6*Real.sqrt p by linarith only [hh]) 2
    nlinarith only [h,hS,pbig]
  have c := chamberCubeDensity_le (show 4096 ≤ p by omega)
  have Cp : 0 ≤ 144*65536*chamberCubeDensity p/(p:ℝ)^3 := by positivity [(chamberCubeDensity_pos (show 7<p by omega)).le]
  have cost : (40*(p:ℝ))*(144*65536*chamberCubeDensity p/(p:ℝ)^3) ≤ (p:ℝ)⁻¹ := by
    rw [←mul_div_assoc,div_le_iff₀ (pow_pos hp0 _)]
    have e : (p:ℝ)⁻¹*(p:ℝ)^3=(p:ℝ)^2 := by field_simp
    rw [e]
    have b := mul_le_mul_of_nonneg_left c hp0.le
    nlinarith only [b,mul_le_mul_of_nonneg_left pbig hp0.le]
  have reg := mul_le_mul_of_nonneg_left d (show 0 ≤ eta+(1+t*(14+rad p))^2 by positivity)
  have reg' := reg.trans (mul_le_mul_of_nonneg_right regular (by positivity))
  unfold chamberCollisionPrice
  rw [show (((1/100:ℚ):ℝ))=eta by norm_num [eta],show (((67/40:ℚ):ℝ))=t by norm_num [t],
    abs_of_pos (show 0<t by norm_num [t]),show 1/Real.sqrt p=rad p by rw [one_div]; rfl]
  change (eta+(1+t*(14+rad p))^2)*collisionPrice p+
    (eta+(1+t*(13/5*Real.sqrt p))^2)*(144*65536*chamberCubeDensity p/(p:ℝ)^3) ≤ _
  have last := (mul_le_mul_of_nonneg_right exceptional Cp).trans cost
  linarith only [reg',last,inv_nonneg.mpr hp0.le]

variable [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

theorem weighted_coll_bound (hp : 2^45 ≤ p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (h6 : 6 ≤ Fintype.card (ZMod p)) (f g : Full p→ℝ) :
    |kernelForm (halfLaw h6) (halfLaw h6) weightedColl f g| ≤ (60000*(p:ℝ)⁻¹)*nrm (halfLaw h6) f*nrm (halfLaw h6) g := by
  let μ := halfLaw (F:=ZMod p) h6
  have sym (x y : Full p) : weightedColl x y=weightedColl y x := by unfold weightedColl; rw [W_sym x y,coll_sym x y]
  apply bilinear μ weightedColl sym _ f g
  apply L20Cap.schur_test μ weightedColl (fun x y => show 0 ≤ collK x y*W x y from mul_nonneg
    (collK_nonneg (JointRows.PaleyGauss.chi_neg_one h3) x y) (by unfold W; positivity)) sym
  intro x hx
  have hx' : Avoid x := by by_contra he; exact (ne_of_gt hx) (halfLaw_weight_off h6 he)
  let hn := injLabellings_G6_nonempty h6
  have row := weightedChamberCollision_row w h3 (by omega) (67/40) (1/100) (by norm_num)
    hn (labels x) ((labels_mem x).mpr hx')
  rw [graphLaw_eq_halfLaw h6 hn] at row
  apply LE.le.trans _ (row.trans (coll_price hp))
  apply le_of_eq; apply μ.expect_congr; intro y
  rw [weightedColl,weightedChamberCollision,collK_eq (JointRows.PaleyGauss.chi_neg_one h3),Sarkozy.Extraction.collisionKernelColl_eq]
  congr 1
  simp only [W,H,coherentWeight,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one]

theorem plain_coll_bound (hp : 2^45 ≤ p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (h6 : 6 ≤ Fintype.card (ZMod p)) (f g : Full p→ℝ) :
    |kernelForm (halfLaw h6) (halfLaw h6) collK f g| ≤ (98*(p:ℝ)⁻¹)*nrm (halfLaw h6) f*nrm (halfLaw h6) g := by
  apply bilinear _ _ coll_sym _ f g
  intro v
  have D := hD_balanced w (JointRows.PaleyGauss.chi_neg_one h3)
    (by rw [ZMod.card]; omega : 64 ≤ Fintype.card (ZMod p)) v
  apply D.trans
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  simpa only [collisionPrice,ZMod.card] using D_bound (show 2^24 ≤ p by omega)

theorem covariance (hp : 2^45 ≤ p) (h3 : p%4=3) (w : WeilBound (ZMod p)) (four : Target.FourCycle)
    (h6 : 6 ≤ Fintype.card (ZMod p)) (f g : Full p→ℝ) :
    |kernelForm (halfLaw h6) (halfLaw h6) covK f g| ≤ (27000*(p:ℝ)⁻¹)*nrm (halfLaw h6) f*nrm (halfLaw h6) g := by
  apply bilinear _ _ (fun x y => by unfold covK; rw [H_sym x y]; unfold Ksoft; ring) _ f g
  intro v
  have D := coherent_covariance_actual_26400 w four h3 (by omega : 2^40 ≤ p) v
  apply D.trans
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have h := mul_le_mul_of_nonneg_left (privateCompression_le (show 4096 ≤ p by omega)) (show 0 ≤ 26400*(p:ℝ)⁻¹ by positivity)
  linarith only [h,show 0 ≤ (p:ℝ)⁻¹ by positivity]

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent
