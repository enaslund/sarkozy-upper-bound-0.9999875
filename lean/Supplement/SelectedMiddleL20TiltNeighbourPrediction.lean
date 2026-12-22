module

public import Supplement.SelectedMiddleL20TiltPinDensity
public import Supplement.SelectedMiddleL20TiltPrivatePrediction

/-! Two-mark prediction on the true pinned core-pair support. The two
marked sites contribute the leading square-root-of-two constant. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.CoreFibre
open Finset Sarkozy.Cuts Sarkozy.L20Cap Sarkozy.Recentering Sarkozy.PositiveRoots Sarkozy.SpectralC.TwoLabel
open Sarkozy.Labellings PairTransform
variable {p : ℕ} [Fact p.Prime]

noncomputable def softNeighbour (side : Bool) (b : PairT (ZMod p)) (u : ZMod p) : ℝ :=
  (1+direction side*chi (u-b.val.1))*(1+direction side*chi (u-b.val.2))

theorem direction_abs (side : Bool) : |direction side|=1 := by cases side <;> norm_num [direction]
theorem direction_square (side : Bool) : direction side^2=1 := by cases side <;> norm_num [direction]

theorem neighbour_range (side : Bool) (b : PairT (ZMod p)) (u : ZMod p) :
    0 ≤ neighbour side b u ∧ neighbour side b u ≤ 4 ∧ neighbour side b u^2=4*neighbour side b u := by
  unfold neighbour
  split <;> norm_num

theorem soft_compare (side : Bool) (b : PairT (ZMod p)) (u : ZMod p) :
    0 ≤ softNeighbour side b u-neighbour side b u ∧
    softNeighbour side b u-neighbour side b u ≤ (if u=b.val.1 then 2 else 0)+(if u=b.val.2 then 2 else 0) := by
  have char (x : ZMod p) : (u=x ∧ chi (u-x)=0) ∨ (u≠x ∧ (chi (u-x)=1 ∨ chi (u-x)= -1)) := by
    by_cases h : u=x
    · exact Or.inl ⟨h,by simp [h,chi_zero]⟩
    · exact Or.inr ⟨h,chi_of_ne (sub_ne_zero.mpr h)⟩
  rcases char b.val.1 with ⟨h1,e⟩|⟨h1,e|e⟩ <;>
    rcases char b.val.2 with ⟨h2,f⟩|⟨h2,f|f⟩ <;> cases side <;>
    unfold softNeighbour neighbour <;> rw [e,f] <;> norm_num [direction,h1,h2] <;> simp_all [chi_zero] <;> norm_num

theorem soft_expand (side : Bool) (b : PairT (ZMod p)) (u : ZMod p) :
    softNeighbour side b u=1+direction side*chi (u-b.val.1)+direction side*chi (u-b.val.2)+
      chi (u-b.val.1)*chi (u-b.val.2) := by
  unfold softNeighbour
  linear_combination chi (u-b.val.1)*chi (u-b.val.2)*(direction_square side)

theorem neighbour_mean (hp : p≠2) (side : Bool) (b : PairT (ZMod p)) :
    (fieldLaw p).expect (neighbour side b) ≤ 1 := by
  have hF : ringChar (ZMod p)≠2 := by rwa [ZMod.ringChar_zmod_n]
  apply ((fieldLaw p).expect_mono (fun u => sub_nonneg.mp (soft_compare side b u).1)).trans
  rw [fieldLaw,FiniteLaw.expect_uniform,ZMod.card]
  simp only [soft_expand,sum_add_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_one,←mul_sum,
    L20Cap.sum_chi_shift hF,mul_zero,add_zero,sum_chi_mul_chi hF,b.property,ite_false]
  have p0 : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [div_le_iff₀ p0]; linarith

theorem soft_first_off (h3 : p%4=3) (w : WeilBound (ZMod p)) (side : Bool) (b : PairT (ZMod p))
    (z : ZMod p) (h0 : z≠b.val.1) (h1 : z≠b.val.2) :
    |firstMoment (softNeighbour side b) z| ≤ 4*(Real.sqrt p)⁻¹ := by
  have p0 : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  let v : Fin 2→ZMod p := ![b.val.1,b.val.2]
  have hi : Function.Injective v := by intro i j e; fin_cases i <;> fin_cases j <;> simp_all [v,Ne.symm,b.property]
  have hS (S : Finset (Fin 2)) : z∉S.image v := by
    intro h; obtain ⟨i,_,e⟩ := mem_image.mp h
    fin_cases i <;> simp_all [v,Ne.symm]
  have a := inserted_sum w h3 v hi {0} z (hS _)
  have c := inserted_sum w h3 v hi {1} z (hS _)
  have d := inserted_sum w h3 v hi {0,1} z (hS _)
  simp only [prod_singleton,card_singleton,Nat.cast_one,one_mul] at a c
  rw [card_pair (by decide : (0:Fin 2)≠1)] at d
  simp only [prod_pair (by decide : (0:Fin 2)≠1),Nat.cast_ofNat] at d
  have one : (∑ u : ZMod p,chi (z-u))=0 := by
    rw [sum_chi_sub (by rw [ZMod.ringChar_zmod_n]; omega)]
  have e (u : ZMod p) : softNeighbour side b u*chi (z-u)=chi (z-u)+
      direction side*(chi (u-v 0)*chi (z-u))+direction side*(chi (u-v 1)*chi (z-u))+
        (chi (u-v 0)*chi (u-v 1))*chi (z-u) := by rw [soft_expand]; change _=chi (z-u)+direction side*(chi (u-b.val.1)*chi (z-u))+direction side*(chi (u-b.val.2)*chi (z-u))+(chi (u-b.val.1)*chi (u-b.val.2))*chi (z-u); ring
  rw [firstMoment,fieldLaw,FiniteLaw.expect_uniform,ZMod.card,abs_div,abs_of_pos (by positivity : (0:ℝ)<p)]
  simp only [e,sum_add_distrib,one,zero_add,←mul_sum]
  rw [div_le_iff₀ (by positivity : (0:ℝ)<p)]
  have H := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
    (show |direction side*(∑ u,chi (u-v 0)*chi (z-u))|≤Real.sqrt p by rw [abs_mul,direction_abs,one_mul]; exact a)
    (show |direction side*(∑ u,chi (u-v 1)*chi (z-u))|≤Real.sqrt p by rw [abs_mul,direction_abs,one_mul]; exact c))) d)
  apply H.trans_eq
  have root : 0<Real.sqrt (p:ℝ) := Real.sqrt_pos.mpr (by positivity)
  field_simp
  linarith only [Real.sq_sqrt (Nat.cast_nonneg p)]

theorem neighbour_first_off (h3 : p%4=3) (w : WeilBound (ZMod p)) (side : Bool) (b : PairT (ZMod p))
    (z : ZMod p) (h0 : z≠b.val.1) (h1 : z≠b.val.2) :
    |firstMoment (neighbour side b) z| ≤ 4*(Real.sqrt p)⁻¹+4*(p:ℝ)⁻¹ := by
  let m := neighbour side b
  let t := softNeighbour side b
  let D := fun u => (t u-m u)*chi (z-u)
  have line : firstMoment m z=firstMoment t z-(fieldLaw p).expect D := by
    unfold firstMoment
    rw [←FiniteLaw.expect_sub]
    apply (fieldLaw p).expect_congr; intro u; unfold D; ring
  rw [line]
  apply (abs_sub _ _).trans (add_le_add (soft_first_off h3 w side b z h0 h1) _)
  apply ((fieldLaw p).abs_expect_le _).trans
  have e (u : ZMod p) : |D u| ≤ (if u=b.val.1 then 2 else 0)+(if u=b.val.2 then 2 else 0) := by
    dsimp only [D]; rw [abs_mul,abs_of_nonneg (soft_compare side b u).1]
    exact (mul_le_of_le_one_right (soft_compare side b u).1 (abs_chi_le_one _)).trans (soft_compare side b u).2
  apply ((fieldLaw p).expect_mono e).trans_eq
  rw [fieldLaw,FiniteLaw.expect_uniform,ZMod.card,sum_add_distrib]
  simp only [sum_ite_eq',mem_univ,ite_true]
  ring

variable [Nonempty (PairT (ZMod p))]
theorem neighbour_prediction (hp : 2^30≤p) (h3 : p%4=3) (w : WeilBound (ZMod p)) (side : Bool) (b : PairT (ZMod p)) :
    nrm pairLaw (predict (productWeight (neighbour side b))) ≤
      (Real.sqrt p)⁻¹*(14142136/10000000+(Real.sqrt p)⁻¹) := by
  let r := (Real.sqrt (p:ℝ))⁻¹
  let m := neighbour side b
  let A : Finset (ZMod p) := {b.val.1,b.val.2}
  have d := Protected.Features.Schur.Uniform.primeRange (show 2^24≤p by omega)
  have r0 : 0<r := d.radius.pos
  have small : r ≤ 1/32768 := by
    have h : (32768:ℝ) ≤ Real.sqrt p := (Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)).mpr (by exact_mod_cast hp)
    exact (inv_anti₀ (by norm_num) h).trans_eq (by norm_num)
  have qeq : (p:ℝ)⁻¹=r^2 := d.square
  have D : 0<1-r^2 := by linarith only [d.sq_small]
  have M := neighbour_mean (by omega : p≠2) side b
  have H (z : ZMod p) := second_bounds (fun u => (neighbour_range side b u).1)
    (fun u => (neighbour_range side b u).2.1) z
  have B (z : ZMod p) : secondMoment m z ≤ 4 := (H z).2.trans (by linarith only [M])
  have mark (z : ZMod p) (_hz : z∈A) : |feature m z| ≤ 1+6*r^2 := by
    have h := feature_abs z ((first_abs_le (fun u => (neighbour_range side b u).1) z).trans M) (H z).1 (B z)
    rw [qeq] at h
    apply h.trans; rw [div_le_iff₀ D]
    nlinarith only [mul_nonneg (sq_nonneg r) (show 0 ≤ 1/6-r^2 by linarith only [d.sq_small])]
  have other (z : ZMod p) (hz : z∉A) : |feature m z| ≤ 21*r^2 := by
    have h0 : z≠b.val.1 := fun h => hz (by simp [A,h])
    have h1 : z≠b.val.2 := fun h => hz (by simp [A,h])
    have h := feature_abs z (neighbour_first_off h3 w side b z h0 h1) (H z).1 (B z)
    rw [qeq] at h
    apply h.trans; rw [div_le_iff₀ D]
    change (4*r+4*r^2)^2 + r^2*4 ≤ 21*r^2*(1-r^2)
    nlinarith only [mul_nonneg (sq_nonneg r) (sub_nonneg.mpr small),
      mul_nonneg (sq_nonneg r) (show 0 ≤ 1/32000-r^2 by linarith only [d.sq_small]),sq_nonneg r]
  have card : A.card ≤ 2 := by rw [show A={b.val.1,b.val.2} from rfl,card_pair b.property]
  have h := exceptional_bound A 2 card (feature m) mark other
  rw [qeq] at h
  apply (product_norm (by omega) m).trans
  apply (abs_le_of_sq_le_sq' (h.trans _) (show 0 ≤ r*(14142136/10000000+r) by positivity)).2
  push_cast
  have h1 := mul_nonneg (pow_nonneg r0.le 3) (sub_nonneg.mpr small)
  have h2 := mul_nonneg (pow_nonneg r0.le 4) (show 0 ≤ 1-r^2 by linarith only [d.sq_small])
  nlinarith only [h1,h2,sq_nonneg r,pow_nonneg r0.le 3]

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.CoreFibre
