module

public import Supplement.SelectedMiddleCoherentModulation
public import Sarkozy.PositiveRoots.CoherentRectangleNorms

/-! In the coherent linear error, the part with two centered arms and at least
one nonstar arm already has the required order on the independent product.
The estimate uses the centered rectangle's 5.9 bound and its 282 nonstar bound. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent.Expansion
open Finset Sarkozy.Cuts Sarkozy.L20Cap Sarkozy.Recentering Sarkozy.PositiveRoots Sarkozy.Labellings
open Sarkozy.PositiveRoots.CoherentFrame
open Protected.PrivatePin (fullLaw)
variable {p : ℕ} [Fact p.Prime] [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

/-- The three signed products in the expansion of the two centered arms,
leaving their star/star product for separate estimation. -/
noncomputable def nonstarInteraction (x y : Full p) :=
  swap Rc rectangleRemainder x y+swap rectangleRemainder Rc x y-swap rectangleRemainder rectangleRemainder x y

omit [Nonempty (CoreT (ZMod p))] in
theorem centered_arms (hp2 : p≠2) (x y : Full p) :
    swap Rc Rc x y=swap rectangleStar rectangleStar x y+nonstarInteraction x y := by
  have e (C : CoreT (ZMod p)) (b : PairT (ZMod p)) : Rc C b=rectangleStar C b+rectangleRemainder C b := by
    rw [Rc,rectangle_rank_star_remainder hp2]; ring
  unfold nonstarInteraction swap
  simp only [e]; ring

theorem score_swap (A B : CoreT (ZMod p)→PairT (ZMod p)→ℝ) {a b : ℝ} (ha : 0≤a) (hb : 0≤b)
    (hA : ∀ f,nrm coreLaw (recOp pairLaw A f) ≤ a*nrm pairLaw f)
    (hB : ∀ f,nrm coreLaw (recOp pairLaw B f) ≤ b*nrm pairLaw f) (f g : Full p→ℝ) :
    |kernelForm (fullLaw p) (fullLaw p) (scoreTerm (swap A B)) f g| ≤
      ((13/5)*Real.sqrt p*(a*b))*nrm (fullLaw p) f*nrm (fullLaw p) g :=
  score_bound _ _ (mul_nonneg ha hb) (Protected.mixed_form coreLaw coreLaw pairLaw A B ha hb hA hB) f g

theorem nonstar_interaction_bound (hp : 2^45≤p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (four : Target.FourCycle) (f g : Full p→ℝ) :
    |kernelForm (fullLaw p) (fullLaw p) (scoreTerm nonstarInteraction) f g| ≤
      (8653*(p:ℝ)⁻¹)*nrm (fullLaw p) f*nrm (fullLaw p) g := by
  let a := (59/10:ℝ)*rad p
  let b := 282*(p:ℝ)⁻¹
  have ha : 0 ≤ a := by dsimp [a]; positivity [rad_pos (p:=p)]
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hA := rectangle_centered_norm_small_40 w four h3 (show 2^40≤p by omega)
  have hB := rectangleRemainder_norm w four h3 (show 2^40≤p by omega)
  have AB := score_swap Rc rectangleRemainder ha hb hA hB f g
  have BA := score_swap rectangleRemainder Rc hb ha hB hA f g
  have BB := score_swap rectangleRemainder rectangleRemainder hb hb hB hB f g
  let A := scoreTerm (swap (p:=p) Rc rectangleRemainder)
  let B := scoreTerm (swap (p:=p) rectangleRemainder Rc)
  let C := scoreTerm (swap (p:=p) rectangleRemainder rectangleRemainder)
  have e : (scoreTerm nonstarInteraction : Full p→Full p→ℝ)=fun x y => 1*A x y+1*B x y+(-1)*C x y := by
    funext x y; dsimp only [A,B,C,scoreTerm,nonstarInteraction]; ring
  rw [e,kernelForm_add3,one_mul,one_mul,neg_one_mul]
  apply ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (le_of_eq (abs_neg _)))).trans
  apply (add_le_add (add_le_add AB BA) BB).trans
  have fac : (13/5:ℝ)*Real.sqrt p*(a*b)+(13/5)*Real.sqrt p*(b*a)+(13/5)*Real.sqrt p*(b*b) ≤ 8653*(p:ℝ)⁻¹ := by
    dsimp only [a,b]
    rw [rad_sq]
    have h := rad_sqrt (p:=p)
    have e : (13/5:ℝ)*Real.sqrt p*((59/10*rad p)*(282*rad p^2))+
        (13/5)*Real.sqrt p*((282*rad p^2)*(59/10*rad p))+
        (13/5)*Real.sqrt p*((282*rad p^2)*(282*rad p^2)) =
        ((13/5)*(2*(59/10)*282+282^2*rad p))*(rad p)^2*(Real.sqrt p*rad p) := by ring
    rw [e,h,mul_one]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    linarith only [rad_small hp]
  rw [←add_mul,←add_mul,←add_mul,←add_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right fac (nrm_nonneg _ _)) (nrm_nonneg _ _)

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent.Expansion
