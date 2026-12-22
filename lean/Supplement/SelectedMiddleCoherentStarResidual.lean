module

public import Supplement.SelectedMiddleCoherentColumnBound
public import Supplement.SelectedMiddleCoherentRankRank
public import Supplement.SelectedMiddleCoherentRankNonstar

/-! The coherent signed linear chamber estimate after discharging every term
with a nonstar rectangle remainder, and the term with two rank arms. The
remaining kernel has precisely the rank/star and star/star terms. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent.Expansion
open Sarkozy.Cuts Sarkozy.Recentering Sarkozy.PositiveRoots Sarkozy.L20Cap Sarkozy.Labellings
open Sarkozy.PositiveRoots.CoherentFrame
open Protected.PrivatePin (fullLaw)
variable {p : ℕ} [Fact p.Prime] [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

theorem nonstar_signed_bound (hp : 2^45≤p) (h3 : p%4=3) (w : WeilBound (ZMod p)) (four : Target.FourCycle)
    (f : Full p→ℝ) : |kernelForm (fullLaw p) (fullLaw p) (scoreTerm nonstarInteraction) f f| ≤
      (6656*(p:ℝ)⁻¹)*nrm (fullLaw p) f^2 := by
  let a := (59/10:ℝ)*rad p
  let b := 282*(p:ℝ)⁻¹
  have ha : 0≤a := by dsimp [a]; positivity [rad_pos (p:=p)]
  have hb : 0≤b := by dsimp [b]; positivity
  have hA := rectangle_centered_norm_small_40 w four h3 (show 2^40≤p by omega)
  have hB := rectangleRemainder_norm w four h3 (show 2^40≤p by omega)
  have h (u v : Full p→ℝ) : |kernelForm (fullLaw p) (fullLaw p) nonstarInteraction u v| ≤
      (a*b+b*a+b*b)*nrm (fullLaw p) u*nrm (fullLaw p) v := by
    let A := swap (p:=p) Rc rectangleRemainder
    let B := swap (p:=p) rectangleRemainder Rc
    let C := swap (p:=p) rectangleRemainder rectangleRemainder
    have eq : (nonstarInteraction : Full p→Full p→ℝ)=fun x y => 1*A x y+1*B x y+(-1)*C x y := by
      funext x y; dsimp only [nonstarInteraction,A,B,C]; ring
    rw [eq,kernelForm_add3,one_mul,one_mul,neg_one_mul]
    apply ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (le_of_eq (abs_neg _)))).trans
    apply (add_le_add (add_le_add (Protected.mixed_form coreLaw coreLaw pairLaw Rc rectangleRemainder ha hb hA hB u v)
      (Protected.mixed_form coreLaw coreLaw pairLaw rectangleRemainder Rc hb ha hB hA u v))
      (Protected.mixed_form coreLaw coreLaw pairLaw rectangleRemainder rectangleRemainder hb hb hB hB u v)).trans_eq
    unfold fullLaw; ring
  apply (CharacterColumns.score_bound_two _ _ (by positivity) h f).trans
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  dsimp only [a,b]; rw [rad_sq]
  calc _ = (2*(2*(59/10)*282+282^2*rad p))*rad p^2*(Real.sqrt p*rad p) := by ring
       _ ≤ _ := by rw [rad_sqrt,mul_one]; apply mul_le_mul_of_nonneg_right _ (sq_nonneg _); linarith only [rad_small hp]

noncomputable def starOnly (x y : Full p) := swap rectangleStar rankArm x y+swap rankArm rectangleStar x y+swap rectangleStar rectangleStar x y

omit [Nonempty (CoreT (ZMod p))] in
theorem split (h2 : p≠2) (x y : Full p) : linearError x y =
    scoreTerm starOnly x y+scoreTerm nonstarInteraction x y+scoreTerm rankNonstar x y+scoreTerm rankRank x y := by
  unfold linearError Ksoft scoreTerm starOnly nonstarInteraction rankNonstar rankRank swap rankArm Rc
  simp only [rectangle_rank_star_remainder h2]; ring

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent.Expansion

namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent
open Sarkozy.Cuts Sarkozy.Recentering Sarkozy.PositiveRoots Sarkozy.L20Cap Sarkozy.Labellings
open Protected.PrivatePin (fullLaw)

/-- The independent signed star interaction. All other terms of the 12500/p
linear estimate have been proved directly. -/
def StarLower (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))] (f : Full p→ℝ), (fullLaw p).expect f=0 →
    -(4452*(p:ℝ)⁻¹)*nrm (fullLaw p) f^2 ≤ kernelForm (fullLaw p) (fullLaw p) (Expansion.scoreTerm Expansion.starOnly) f f

theorem linear_of_star {p : ℕ} [Fact p.Prime] (hp : 2^45≤p) (h3 : p%4=3) (w : Target.Weil)
    (four : Target.FourCycle) (s : StarLower p) : LinearLower p := by
  intro c b f hf
  let ν := fullLaw p
  have hw := weilBound_of_target w p (by omega)
  have A := Expansion.nonstar_signed_bound hp h3 hw four f
  have B := Expansion.rank_nonstar_bound hp h3 hw four f f
  have C := Expansion.rank_rank_bound hp h3 w f f
  have S := s f hf
  rw [funext (fun x => funext (Expansion.split (show p≠2 by omega) x))]
  rw [Layer.kernelForm_add_kernel,Layer.kernelForm_add_kernel,Layer.kernelForm_add_kernel]
  linarith only [S,(abs_le.mp A).1,(abs_le.mp B).1,(abs_le.mp C).1]

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent

namespace Sarkozy.RecordInduction.MiddleRoot
open Sarkozy.PartV
open Tilt.Resummed (piece)

structure StarCoherentLayerEstimates : Prop where
  individual : ∀ (j : Fin 6) (p : ℕ) [Fact p.Prime], p%4=3 → pieceStart (piece j) ≤ p →
    p<pieceStop (piece j) → L20.Tilted.SelectedPrice.SoftLower j p
  coherentStar : ∀ (p : ℕ) [Fact p.Prime], p%4=3 → pieceStart 32 ≤ p → p<pieceStop 32 →
    L20.Tilted.Coherent.StarLower p
  coherentLayer : ∀ (p : ℕ) [Fact p.Prime], p%4=3 → pieceStart 32 ≤ p → p<pieceStop 32 → AtPrime 32 .layer p

theorem independentLinear_of_star (w : Target.Weil) (four : Target.FourCycle) (h : StarCoherentLayerEstimates) :
    IndependentLinearCoherentLayerEstimates where
  individual := h.individual
  coherentLinear p _ h3 hp hs := L20.Tilted.Coherent.linear_of_star
    ((show pieceStart 32=2^45 by decide +kernel) ▸ hp) h3 w four (h.coherentStar p h3 hp hs)
  coherentLayer := h.coherentLayer

end Sarkozy.RecordInduction.MiddleRoot
