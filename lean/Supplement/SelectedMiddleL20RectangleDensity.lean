module

public import Supplement.SelectedMiddleL20FirstMoment

/-! Uniform coordinate masses and the 36 possible cross collisions for two
independent, softened six-label rectangles. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Protected.Features.Schur
open Finset Sarkozy.L20Cap Sarkozy.Cuts Sarkozy.Recentering Sarkozy.PositiveRoots.CoherentFrame
open Sarkozy.JointRows.StarOps (expect_finset_sum)
open PrivatePin (Full fullLaw)

variable {p : ℕ} [Fact p.Prime]
noncomputable def rectangleWeight (x : Full p) := Rk x.1 x.2

variable [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

noncomputable def rectangleMass (p : ℕ) [Fact p.Prime] [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))] :=
  (fullLaw p).expect rectangleWeight

theorem fullLaw_uniform : fullLaw p = FiniteLaw.uniform (Full p) := FiniteLaw.uniform_product

theorem rectangleMass_eq : rectangleMass p = coreLaw.expect (rmass (F:=ZMod p)) :=
  FiniteLaw.expect_product _ _ _

theorem weighted_coordinate (i : Fin 6) (z : ZMod p) :
    (fullLaw p).expect (fun x => if labels x i = z then rectangleWeight x else 0) = rectangleMass p/p := by
  let f (s : ZMod p) (x : Full p) := if labels x i=s then rectangleWeight x else 0
  have shift (s : ZMod p) : (fullLaw p).expect (f s)=(fullLaw p).expect (f z) := by
    let e := (affCoreEquiv quadraticChar_one' (z-s)).prodCongr (affPairEquiv one_ne_zero (z-s))
    have h := PartV.uniform_expect_equiv e (f z)
    rw [←fullLaw_uniform] at h
    apply Eq.trans _ h
    apply FiniteLaw.expect_congr
    intro x
    change f s x=f z (transl (z-s) x)
    have he : labels x i + (z-s) = z ↔ labels x i=s := by rw [←eq_sub_iff_add_eq, show z-(z-s)=s by abel]
    dsimp only [f,rectangleWeight]
    simp only [labels_transl,he]
    change _ = if labels x i=s then Rk (affCoreEquiv quadraticChar_one' (z-s) x.1) (affPairEquiv one_ne_zero (z-s) x.2) else 0
    rw [Rk_affine quadraticChar_one']
  have es : (∑ s : ZMod p,(fullLaw p).expect (f s))=rectangleMass p := by
    rw [←expect_finset_sum]
    apply FiniteLaw.expect_congr
    intro x
    simp
  simp_rw [shift] at es
  rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_comm] at es
  exact (eq_div_iff (by exact_mod_cast (Fact.out : p.Prime).ne_zero)).mpr es

theorem rectangle_coordinate_collision (i j : Fin 6) :
    ((fullLaw p).product (fullLaw p)).expect (fun xy =>
      if labels xy.1 i=labels xy.2 j then rectangleWeight xy.1*rectangleWeight xy.2 else 0) =
      rectangleMass p^2/p := by
  rw [FiniteLaw.expect_product]
  have e (x y : Full p) : (if labels x i=labels y j then rectangleWeight x*rectangleWeight y else 0) =
      rectangleWeight x * (if labels y j=labels x i then rectangleWeight y else 0) := by
    by_cases h : labels x i=labels y j <;> simp only [h,eq_comm,ite_true,ite_eq_right,not_false_eq_true,mul_zero]
  simp_rw [e,FiniteLaw.expect_const_mul,weighted_coordinate]
  rw [FiniteLaw.expect_mul_const]
  change rectangleMass p*(rectangleMass p/p)=_
  ring

theorem disjoint_rectangle_mass (h3 : p%4=3) :
    (1-36/(p:ℝ))*rectangleMass p^2 ≤ ((fullLaw p).product (fullLaw p)).expect
      (fun xy => if Disj xy.1 xy.2 then rectangleWeight xy.1*rectangleWeight xy.2 else 0) := by
  let μ := (fullLaw p).product (fullLaw p)
  let weight (xy : Full p × Full p) := rectangleWeight xy.1*rectangleWeight xy.2
  let pin (xy : Full p × Full p) (e : Fin 6×Fin 6) := if labels xy.1 e.1=labels xy.2 e.2 then weight xy else 0
  have pos (xy : Full p × Full p) : 0≤weight xy :=
    mul_nonneg (Rk_nonneg_actual h3 _ _) (Rk_nonneg_actual h3 _ _)
  have hp (xy : Full p × Full p) : weight xy-(∑ e, pin xy e) ≤ if Disj xy.1 xy.2 then weight xy else 0 := by
    have hpin (e) : 0≤pin xy e := by unfold pin; split <;> positivity [pos xy]
    by_cases hd : Disj xy.1 xy.2
    · rw [ite_eq_left hd]
      exact sub_le_self _ (sum_nonneg fun e _ => hpin e)
    · rw [ite_eq_right hd,sub_nonpos]
      unfold Disj at hd
      push Not at hd
      obtain ⟨i,j,h⟩ := hd
      exact (show weight xy=pin xy (i,j) from (ite_eq_left h).symm).le.trans
        (single_le_sum (fun e _ => hpin e) (mem_univ (i,j)))
  have hb := μ.expect_mono hp
  have hw : μ.expect weight=rectangleMass p^2 := by
    rw [FiniteLaw.expect_product]
    simp only [weight,FiniteLaw.expect_const_mul,FiniteLaw.expect_mul_const,rectangleMass,pow_two]
  have he (e : Fin 6×Fin 6) : μ.expect (fun xy => pin xy e)=rectangleMass p^2/p :=
    rectangle_coordinate_collision _ _
  rw [FiniteLaw.expect_sub,hw,expect_finset_sum] at hb
  simp only [he,sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat] at hb
  exact le_trans (by ring_nf; exact le_rfl) hb

end Sarkozy.RecordInduction.MiddleRoot.L20.Protected.Features.Schur
