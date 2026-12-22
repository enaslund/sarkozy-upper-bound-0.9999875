module

public import Supplement.SelectedMiddleL20TiltCubicMixedArms

/-! The complementary subspace annihilates every score placement with two row-mass
arms. The two centered arms have already been bounded. Replacing a remaining arm
by its two explicit star kernels therefore isolates the last mixed comparison. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.LinearChamber
open Finset Sarkozy.Cuts Sarkozy.Recentering Sarkozy.PositiveRoots Sarkozy.L20Cap Sarkozy.Labellings
open Protected.PrivatePin (fullLaw)
open Protected.Features Protected.Features.Schur
open Sarkozy.PositiveRoots.CoherentFrame (rectangleStar rectangleRemainder)

/-- The unweighted linear score from the protected mean-zero subspace to its complement. -/
def MixedError (p : ℕ) [Fact p.Prime] [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))] : Prop :=
  ∀ F : Full p→ℝ, -1715*(p:ℝ)⁻¹*nrm (fullLaw p) (H F)*nrm (fullLaw p) (P F) ≤
    kernelForm (fullLaw p) (fullLaw p) linearScore (H F) (P F)

theorem MixedError.toComplementaryErrors {p : ℕ} [Fact p.Prime]
    [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))] (h : MixedError p)
    (hp : 2^30≤p) (h3 : p%4=3) (w : Target.Weil) (ao : Target.AhlgrenOno) (four : Target.FourCycle) :
    ComplementaryErrors p := ⟨h,centered_lower_verified hp h3 w ao four⟩

variable {p : ℕ} [Fact p.Prime] [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

noncomputable def oneArm (R : CoreT (ZMod p)→PairT (ZMod p)→ℝ) (x y : Full p) :=
  R x.1 y.2*rmass y.1*etaBar score x y
noncomputable def massScore (x y : Full p) := rmass x.1*rmass y.1*etaBar score x y
noncomputable def starredScore (x y : Full p) := oneArm rectangleStar x y+oneArm rectangleStar y x

omit [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))] in
theorem etaBar_symmetric (x y : Full p) : etaBar score y x=etaBar score x y := by
  unfold etaBar
  simp only [Fin.sum_univ_three,score_swap _ x y]
  change (1/3:ℝ)*(score 2 x y+score 1 x y+score 0 x y)= (1/3:ℝ)*(score 0 x y+score 1 x y+score 2 x y)
  ring

omit [Nonempty (CoreT (ZMod p))] in
theorem score_arm_expansion (h2 : p≠2) (x y : Full p) :
    linearScore x y=(massScore x y+centeredLinear x y)+starredScore x y+
      (oneArm rectangleRemainder x y+oneArm rectangleRemainder y x) := by
  have eq (c : CoreT (ZMod p)) (a : PairT (ZMod p)) : Rc c a=rectangleStar c a+rectangleRemainder c a := by
    rw [Rc,CoherentFrame.rectangle_rank_star_remainder h2];ring
  unfold linearScore centeredLinear centeredSwap starredScore oneArm massScore Ksoft
  rw [etaBar_symmetric x y]
  simp only [CoherentFrame.rectangle_rank_star_remainder h2,eq]
  ring

theorem mass_score_zero (ha : aNorm p≠0) (F G : Full p→ℝ) :
    kernelForm (fullLaw p) (fullLaw p) massScore (H F) G=0 := by
  let ν := fullLaw p
  let A := kernelForm ν ν
  let K (j : Fin 3) (x y : Full p) := rmass x.1*rmass y.1*score j x y
  have core (side : Bool) : A (fun x y=>rmass x.1*rmass y.1*coreCross side x.1 y.1) (H F) G=0 := by
    let u (c : CoreT (ZMod p)) := ν.expect (fun y=>rmass c*rmass y.1*coreCross side c y.1*G y)
    dsimp only [A]
    rw [kernelForm_apply]
    change ip ν (H F) (coreLift u)=0
    rw [ip_comm];exact core_H F u
  have priv : A (K 1) (H F) G=0 := by
    let v (b : PairT (ZMod p)) := aNorm p*ν.expect (fun y=>rmass y.1*pairScoreK b y.2*G y)
    have e : recOp ν (K 1) G=pairLift v := by
      funext x
      change ν.expect (fun y=>rmass x.1*rmass y.1*pairScoreK x.2 y.2*G y)=(rmass x.1/aNorm p)*v x.2
      simp only [mul_assoc,FiniteLaw.expect_const_mul,v]
      field_simp
    dsimp only [A]
    rw [kernelForm_apply]
    change ip ν (H F) (recOp ν (K 1) G)=0
    rw [e,ip_comm];exact pair_H ha F v
  have k0 : A (K 0) (H F) G=0 := core false
  have k2 : A (K 2) (H F) G=0 := core true
  have e : massScore (p:=p)=fun x y=>(1/3:ℝ)*(K 0 x y+K 1 x y+K 2 x y) := by
    funext x y; unfold massScore K etaBar; simp only [Fin.sum_univ_three];ring
  rw [e,kernelForm_smul,Layer.kernelForm_add_kernel,Layer.kernelForm_add_kernel]
  change (1/3:ℝ)*(A (K 0) (H F) G+A (K 1) (H F) G+A (K 2) (H F) G)=0
  rw [k0,priv,k2];ring

theorem two_nonstar_arms (hp : 2^30≤p) (h3 : p%4=3) (w : Target.Weil) (four : Target.FourCycle) (f g : Full p→ℝ) :
    |kernelForm (fullLaw p) (fullLaw p) (fun x y=>oneArm rectangleRemainder x y+oneArm rectangleRemainder y x) f g|≤
      (582*(p:ℝ)⁻¹)*nrm (fullLaw p) f*nrm (fullLaw p) g := by
  let ν := fullLaw p
  let K (j : Fin 3) (x y : Full p) := rectangleRemainder x.1 y.2*rmass y.1*score j x y
  have e : oneArm (p:=p) rectangleRemainder=fun x y=>(1/3:ℝ)*∑ j,K j x y := by
    funext x y; unfold oneArm etaBar K; rw [←mul_sum];ring
  have oriented (a b : Full p→ℝ) : |kernelForm ν ν (oneArm rectangleRemainder) a b|≤(291*(p:ℝ)⁻¹)*nrm ν a*nrm ν b := by
    rw [e]; exact average ν K _ a b (fun j=>nonstar_score_arm hp h3 w four j a b)
  rw [Layer.kernelForm_add_kernel,kernelForm_transpose (fullLaw p) (fullLaw p) (oneArm rectangleRemainder) g f]
  exact ((abs_add_le _ _).trans (add_le_add (oriented f g) (oriented g f))).trans_eq (by ring)

theorem mixed_star_difference (hp : 2^30≤p) (h3 : p%4=3) (w : Target.Weil) (ao : Target.AhlgrenOno)
    (four : Target.FourCycle) (F : Full p→ℝ) :
    let A := kernelForm (fullLaw p) (fullLaw p)
    |A linearScore (H F) (P F)-A starredScore (H F) (P F)|≤
      (696*(p:ℝ)⁻¹)*nrm (fullLaw p) (H F)*nrm (fullLaw p) (P F) := by
  let ν := fullLaw p
  let A := kernelForm ν ν
  have sym (x y : Full p) : centeredLinear x y=centeredLinear y x := by
    unfold centeredLinear centeredSwap;rw [etaBar_symmetric x y];ring
  have ca := Coherent.bilinear ν centeredLinear sym (centered_form_bound hp h3 w ao four) (H F) (P F)
  have cb := two_nonstar_arms hp h3 w four (H F) (P F)
  have rank := mass_score_zero (WeightedRectangle.point_mass (by omega : 1024≤p) h3 w) F (P F)
  dsimp only
  rw [funext (fun x=>funext (score_arm_expansion (by omega : p≠2) x)),Layer.kernelForm_add_kernel,
    Layer.kernelForm_add_kernel,Layer.kernelForm_add_kernel,rank,zero_add]
  rw [show ∀ a b c : ℝ,a+b+c-b=a+c by intros;ring]
  apply ((abs_add_le _ _).trans (add_le_add ca cb)).trans_eq
  ring

/-- A direct sufficient comparison for the unresolved mixed entry. The only participating
arms are the two explicit centered rectangle stars and the physical row mass. -/
theorem mixed_of_starred (hp : 2^30≤p) (h3 : p%4=3) (w : Target.Weil) (ao : Target.AhlgrenOno)
    (four : Target.FourCycle) (star : ∀ F : Full p→ℝ, -1019*(p:ℝ)⁻¹*nrm (fullLaw p) (H F)*nrm (fullLaw p) (P F) ≤
      kernelForm (fullLaw p) (fullLaw p) starredScore (H F) (P F)) : MixedError p := by
  intro F
  have h := (abs_le.mp (mixed_star_difference hp h3 w ao four F)).1
  linarith only [star F,h]

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.LinearChamber
