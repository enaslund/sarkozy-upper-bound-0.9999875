module

public import Supplement.SelectedMiddleL20TiltPrediction
public import Sarkozy.PositiveRoots.CoherentZProduct

/-! A four-mark private weight. Only its four marked field elements can
have a first moment of order one. Their contribution gives the constant 2. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.PairTransform
open Finset Sarkozy.Cuts Sarkozy.L20Cap Sarkozy.Recentering Sarkozy.PositiveRoots Sarkozy.SpectralC.TwoLabel
open Sarkozy.Labellings

variable {p : ℕ} [Fact p.Prime]

theorem inserted_sum {I : Type*} [DecidableEq I] (w : WeilBound (ZMod p)) (h3 : p%4=3)
    (C : I→ZMod p) (hi : Function.Injective C) (S : Finset I) (z : ZMod p) (hz : z∉S.image C) :
    |∑ u : ZMod p,(∏ i∈S,chi (u-C i))*chi (z-u)| ≤ (S.card:ℝ)*Real.sqrt p := by
  have hW := w (insert z (S.image C)) (insert_nonempty ..)
  rw [card_insert_of_notMem hz,card_image_of_injective _ hi,Nat.cast_add_one,ZMod.card] at hW
  have e (u : ZMod p) : (∏ i∈S,chi (u-C i))*chi (z-u)=
      -((quadraticChar (ZMod p) (∏ a∈insert z (S.image C),(u-a)):ℤ):ℝ) := by
    rw [chi_sub_comm (JointRows.PaleyGauss.chi_neg_one h3) z u,prod_insert hz,prod_image hi.injOn,
      map_mul,map_prod,Int.cast_mul,Int.cast_prod]
    unfold chi
    ring
  simp only [e,sum_neg_distrib,abs_neg,←Int.cast_sum]
  simpa only [rootSum,add_sub_cancel_right] using hW

theorem core_first_off (w : WeilBound (ZMod p)) (h3 : p%4=3) (C : CoreT (ZMod p))
    (z : ZMod p) (hz : z∉univ.image C.val) :
    |firstMoment (fun u => Kz u C.val) z| ≤ 32*(Real.sqrt p)⁻¹ := by
  have hp : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hh := Real.sqrt_pos.mpr hp
  have e (u : ZMod p) : Kz u C.val*chi (z-u)=
      ∑ S : Finset (Fin 4),sig S*(psi S u C.val*chi (z-u)) := by
    rw [Kz_expand,sum_mul]
    exact sum_congr rfl fun S _ => by ring
  have b (S : Finset (Fin 4)) : |∑ u,psi S u C.val*chi (z-u)| ≤ (S.card:ℝ)*Real.sqrt p :=
    inserted_sum w h3 _ C.property.1 S z (fun h => hz (image_mono _ (subset_univ _) h))
  unfold firstMoment fieldLaw
  rw [FiniteLaw.expect_uniform,ZMod.card,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  simp only [e]
  rw [sum_comm]
  simp only [←mul_sum]
  apply (abs_sum_le_sum_abs ..).trans
  simp only [abs_mul,CoherentFrame.abs_coreSign,one_mul]
  apply (sum_le_sum (s:=univ) (fun S _ => b S)).trans_eq
  rw [←sum_mul]
  have isum : (∑ S : Finset (Fin 4),S.card)=32 := by decide +kernel
  have csum : (∑ S : Finset (Fin 4),(S.card:ℝ))=32 := by exact_mod_cast isum
  rw [csum]
  field_simp
  linarith only [Real.sq_sqrt hp.le]

theorem first_abs_le {w : ZMod p→ℝ} (hw : ∀ z,0 ≤ w z) (z : ZMod p) :
    |firstMoment w z| ≤ (fieldLaw p).expect w := by
  apply ((fieldLaw p).abs_expect_le _).trans
  apply (fieldLaw p).expect_mono; intro u
  rw [abs_mul,abs_of_nonneg (hw u)]
  exact mul_le_of_le_one_right (hw u) (abs_chi_le_one _)

theorem second_bounds {w : ZMod p→ℝ} {d : ℝ} (hw : ∀ z,0 ≤ w z) (hd : ∀ z,w z ≤ d) (z : ZMod p) :
    0 ≤ secondMoment w z ∧ secondMoment w z ≤ d*(fieldLaw p).expect w := by
  refine ⟨(fieldLaw p).expect_nonneg (fun _ => sq_nonneg _),?_⟩
  rw [←FiniteLaw.expect_const_mul]
  apply (fieldLaw p).expect_mono; intro u
  have b := pow_le_pow_left₀ (abs_nonneg _) (abs_chi_le_one (z-u)) 2
  rw [sq_abs,one_pow] at b
  rw [mul_pow]
  exact (mul_le_of_le_one_right (sq_nonneg _) b).trans (by
    simpa only [pow_two] using mul_le_mul_of_nonneg_right (hd u) (hw u))

theorem feature_abs {w : ZMod p→ℝ} {A B : ℝ} (z : ZMod p) (hA : |firstMoment w z| ≤ A)
    (hB0 : 0 ≤ secondMoment w z) (hB : secondMoment w z ≤ B) :
    |feature w z| ≤ (A^2+(p:ℝ)⁻¹*B)/(1-(p:ℝ)⁻¹) := by
  have hp : (1:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have D : 0<1-(p:ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hp)
  rw [feature,abs_div,abs_of_pos D]
  apply div_le_div_of_nonneg_right _ D.le
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg (sq_nonneg _),abs_of_nonneg (mul_nonneg (by positivity) hB0)]
  have h := pow_le_pow_left₀ (abs_nonneg _) hA 2
  rw [sq_abs] at h
  exact add_le_add h (mul_le_mul_of_nonneg_left hB (by positivity))

variable [Nonempty (PairT (ZMod p))]
theorem private_prediction (hp : 2^30 ≤ p) (h3 : p%4=3) (w : WeilBound (ZMod p)) (C : CoreT (ZMod p)) :
    nrm pairLaw (predict (Rk C))  ≤  (Real.sqrt p)⁻¹*(2+60*(Real.sqrt p)⁻¹) := by
  let r := (Real.sqrt (p:ℝ))⁻¹
  let m := fun u => Kz u C.val
  let A := univ.image C.val
  have d := Protected.Features.Schur.Uniform.primeRange (show 2^24 ≤ p by omega)
  have r0 : 0<r := d.radius.pos
  have small : r ≤ 1/32768 := by
    have h : (32768:ℝ) ≤ Real.sqrt p := (Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)).mpr (by exact_mod_cast hp)
    exact (inv_anti₀ (by norm_num) h).trans_eq (by norm_num)
  have qeq : (p:ℝ)⁻¹=r^2 := d.square
  have D : 0<1-r^2 := by linarith only [d.sq_small]
  have hm : (fieldLaw p).expect m ≤ 1+12*r := by
    have h := (abs_le.mp (Kbar_dev (by rw [ZMod.ringChar_zmod_n]; omega) w C.property.1)).2
    have e : etaL (ZMod p)=2*r^2+11*r := by simpa only [etaL,Protected.Features.eta,ZMod.card] using d.eta_formula
    change Kbar C.val-1 ≤ etaL (ZMod p) at h
    rw [e] at h
    change (FiniteLaw.uniform (ZMod p)).expect _  ≤  _
    rw [FiniteLaw.expect_uniform]
    change Kbar C.val ≤ _
    linarith only [h,show r^2 ≤ r/2 by nlinarith only [mul_nonneg r0.le (show 0 ≤ 1/2-r by linarith only [small])]]
  have m0 (z : ZMod p) : 0 ≤ m z := Kz_nonneg (JointRows.PaleyGauss.chi_neg_one h3) C.property z
  have m16 (z : ZMod p) : m z ≤ 16 := Kz_le (JointRows.PaleyGauss.chi_neg_one h3) C.property z
  have hB (z : ZMod p) := second_bounds m0 m16 z
  have B (z : ZMod p) : secondMoment m z ≤ 17 := (hB z).2.trans (by linarith only [hm,small])
  have mark (z : ZMod p) (_hz : z∈A) : |feature m z| ≤ 1+25*r := by
    have h := feature_abs z ((first_abs_le m0 z).trans hm) (hB z).1 (B z)
    rw [qeq] at h
    apply h.trans; rw [div_le_iff₀ D]
    nlinarith only [mul_nonneg r0.le (sub_nonneg.mpr small),mul_nonneg (sq_nonneg r) (sub_nonneg.mpr small),r0.le]
  have other (z : ZMod p) (hz : z∉A) : |feature m z| ≤ 1042*r^2 := by
    have h := feature_abs z (core_first_off w h3 C z hz) (hB z).1 (B z)
    change |feature m z| ≤ ((32*r)^2+(p:ℝ)⁻¹*17)/(1-(p:ℝ)⁻¹) at h
    rw [qeq] at h
    apply h.trans; rw [div_le_iff₀ D]
    have E := mul_nonneg (sq_nonneg r) (show 0 ≤ 1/1042-r^2 by linarith only [d.sq_small])
    nlinarith only [E]
  have card : A.card ≤ 4 := (card_image_le).trans (by decide)
  have h := exceptional_bound A 4 card (feature m) mark other
  rw [qeq] at h
  apply (product_norm (by omega) m).trans
  apply (abs_le_of_sq_le_sq' (h.trans _) (show 0 ≤ r*(2+60*r) by positivity)).2
  push_cast
  have E := mul_nonneg (pow_nonneg r0.le 3) (sub_nonneg.mpr small)
  nlinarith only [E,pow_nonneg r0.le 3]

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.PairTransform
