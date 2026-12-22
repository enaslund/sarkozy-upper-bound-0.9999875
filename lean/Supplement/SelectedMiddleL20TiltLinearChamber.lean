module

public import Supplement.SelectedMiddleL20TiltHead
public import Supplement.SelectedMiddleL20TiltRowGate

/-! A linear-score sufficient condition for all six individual negative
chamber rows. Its domain excludes the positive mass direction. The square
score, mixed mass/protected block, and mass elimination have physical proofs. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.LinearChamber
open Finset Sarkozy.Cuts Sarkozy.L20Cap Sarkozy.Labellings Sarkozy.Recentering Sarkozy.PositiveRoots
open Protected.PrivatePin (fullLaw)
open Protected.Features Protected.Features.Schur WeightedRectangle
open Tilt.Resummed (piece coefficient)

variable {p : ℕ} [Fact p.Prime] [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

noncomputable def linearKernel (τ t : ℝ) (x y : Full p) :=
  (τ+t^2*PairMeans.sigma p)*Ksoft x y+(2*t)*linearScore x y

theorem split (τ t : ℝ) (F G : Full p→ℝ) :
    let A := kernelForm (fullLaw p) (fullLaw p)
    A (interpolating τ t) F G=A (linearKernel τ t) F G+t^2*A PairSquare.errorKernel F G := by
  dsimp only
  have e : interpolating (p:=p) τ t=fun x y=>linearKernel τ t x y+t^2*PairSquare.errorKernel x y := by
    funext x y; unfold interpolating residualWeight linearKernel linearScore PairSquare.errorKernel;ring
  rw [e,Layer.kernelForm_add_kernel,kernelForm_smul]

noncomputable def headCross (p : ℕ) (t : ℝ) :=
  4*t*(Real.sqrt (p:ℝ))⁻¹+1100*t^2*(p:ℝ)⁻¹

theorem head_cross (hp : 2^30≤p) (h3 : p%4=3) (w : Target.Weil) (ao : Target.AhlgrenOno)
    (four : Target.FourCycle) (τ t : ℝ) (ht : 0≤t) (F : Full p→ℝ) :
    |kernelForm (fullLaw p) (fullLaw p) (interpolating τ t) (H F) (S F)| ≤
      headCross p t*nrm (fullLaw p) (H F)*nrm (fullLaw p) (S F) := by
  let ν := fullLaw p
  let X := H F
  let Y := S F
  let A := kernelForm ν ν
  have soft : A Ksoft X Y=0 := soft_head_H h3 (point_mass (by omega) h3 w) F
  have E := PairSquare.global hp h3 w ao four X Y
  have L := score_head_H hp h3 w ao F
  rw [split]
  change |A (linearKernel τ t) X Y+t^2*A PairSquare.errorKernel X Y|≤_
  unfold linearKernel
  simp only [Layer.kernelForm_add_kernel,kernelForm_smul,soft,mul_zero,zero_add,A] at *
  apply (abs_add_le _ _).trans
  simp only [abs_mul,abs_two,abs_of_nonneg ht,abs_of_nonneg (sq_nonneg t)]
  have b := add_le_add (mul_le_mul_of_nonneg_left L (show 0≤2*t by positivity))
    (mul_le_mul_of_nonneg_left E (sq_nonneg t))
  apply b.trans_eq;unfold headCross;ring

/-- The complete square-score loss on the mass-orthogonal subspace. -/
noncomputable def squareLoss (F : Full p→ℝ) :=
  let n := nrm (fullLaw p)
  (p:ℝ)⁻¹*(3*(n (P F))^2+2200*n (P F)*n (H F)+1100*(n (H F))^2)

theorem square_on_perp (hp : 2^30≤p) (h3 : p%4=3) (w : Target.Weil) (ao : Target.AhlgrenOno)
    (four : Target.FourCycle) (F : Full p→ℝ) :
    -squareLoss F ≤ kernelForm (fullLaw p) (fullLaw p) PairSquare.errorKernel (P F+H F) (P F+H F) := by
  let ν := fullLaw p
  let A := kernelForm ν ν PairSquare.errorKernel
  let X := P F
  let Y := H F
  have b := PairSquare.protected_lower hp h3 w ao four (u F) (v F) (mean_v F)
  have c := (abs_le.mp (PairSquare.global hp h3 w ao four X Y)).1
  have d := (abs_le.mp (PairSquare.global hp h3 w ao four Y Y)).1
  have s : A Y X=A X Y := kernelForm_symm_of ν _ PairSquare.error_symm Y X
  change -(3*(p:ℝ)⁻¹)*nrm ν X^2≤A X X at b
  change -_≤A X Y at c
  change -_≤A Y Y at d
  change -((p:ℝ)⁻¹*(3*(nrm ν X)^2+2200*nrm ν X*nrm ν Y+1100*(nrm ν Y)^2))≤A (X+Y) (X+Y)
  simp only [map_add,LinearMap.add_apply,s]
  linarith only [b,c,d]

/-- Cost of completing the square on the positive mass direction. -/
noncomputable def headCost (τ t b : ℝ) :=
  (headCross p t)^2/(PairMeans.coefficientAt p τ t*aNorm p^2+b)

/-- Remaining signed, linear-score inequality, tested only on the orthogonal complement of the
mass vector. The explicit allowance accounts for the verified square-score and head bounds. -/
def PerpLinearLower (j : Fin 6) (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))] (F : Full p→ℝ),
    let τ : ℝ := SelectedPrice.mixing j
    let t : ℝ := coefficient j
    let b : ℝ := (SelectedPrice.soft j:ℝ)*(Real.sqrt p)⁻¹
    let ν := fullLaw p
    let T := P F+H F;
    -b*nrm ν T^2+t^2*squareLoss F+headCost (p:=p) τ t b*nrm ν (H F)^2 ≤
        kernelForm ν ν (linearKernel τ t) T T

omit [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))] in
theorem soft_of_perp (j : Fin 6) (hp : 2^30≤p) (h3 : p%4=3) (w : Target.Weil) (ao : Target.AhlgrenOno)
    (four : Target.FourCycle) (bound : PerpLinearLower j p) : SelectedPrice.SoftLower j p := by
  intro _ _ F
  let ν := fullLaw p
  let τ : ℝ := SelectedPrice.mixing j
  let t : ℝ := coefficient j
  let b : ℝ := (SelectedPrice.soft j:ℝ)*(Real.sqrt p)⁻¹
  let A := kernelForm ν ν (interpolating τ t)
  let T := P F+H F
  let X := S F
  let n := nrm ν
  let m := PairMeans.coefficientAt p τ t*aNorm p^2
  let d := headCross p t
  let z := headCost (p:=p) τ t b
  have τ0 : 0≤τ := by dsimp only [τ];exact_mod_cast (SelectedPrice.checks j).1
  have t0 : 0≤t := by dsimp only [t]; exact_mod_cast (Tilt.individual_parameters _ (Tilt.Resummed.selected_root j)).1
  have sb : 0<(SelectedPrice.soft j:ℝ) := by
    have q : ∀ j : Fin 6,(0:ℚ)<SelectedPrice.soft j := by decide +kernel
    exact_mod_cast q j
  have b0 : 0<b := mul_pos sb (by positivity)
  have c0 : 0≤PairMeans.coefficientAt p τ t := by
    have h := PairMeans.coefficient_lower (show 2≤p by omega) τ t t0
    have p4 : (4:ℝ)≤p := by exact_mod_cast (show 4≤p by omega)
    have h4 : 0≤1-4/(p:ℝ) := sub_nonneg.mpr ((div_le_one (by positivity)).mpr p4)
    exact (add_nonneg τ0 (mul_nonneg (sq_nonneg _) h4)).trans h
  have g : 0 < m+b := add_pos_of_nonneg_of_pos (mul_nonneg c0 (sq_nonneg _)) b0
  have ha := point_mass (show 1024≤p by omega) h3 w
  have hSS : A X X=m*(n X)^2 := head_diagonal h3 ha τ t F
  have hSP : A X (P F)=0 := head_protected h3 ha τ t F
  have sym (x y) : A x y=A y x := kernelForm_symm_of ν _ (WeightedRectangle.symm τ t) x y
  have hST : -(d*n (H F)*n X) ≤ A X T := by
    change _≤A X (P F+H F)
    rw [map_add,hSP,zero_add,sym]
    exact (abs_le.mp (head_cross hp h3 w ao four τ t t0 F)).1
  have E := square_on_perp hp h3 w ao four F
  have L := bound F
  change -b*n T^2+t^2*squareLoss F+z*n (H F)^2≤kernelForm ν ν (linearKernel τ t) T T at L
  have ht : -b*n T^2+z*n (H F)^2≤A T T := by
    dsimp only [A];rw [split]
    linarith only [L,mul_le_mul_of_nonneg_left E (sq_nonneg t)]
  have elim : 0≤(m+b)*n X^2-2*d*n (H F)*n X+z*n (H F)^2 := by
    change 0≤(m+b)*n X^2-2*d*n (H F)*n X+d^2/(m+b)*n (H F)^2
    field_simp
    nlinarith only [sq_nonneg ((m+b)*n X-d*n (H F))]
  have N : n F^2=n X^2+n T^2 := norm_S_PH ha F
  change -b*n F^2≤A F F
  have de : A F F=A X X+2*A X T+A T T := by
    calc _ = A (X+T) (X+T) := congrArg (fun Z=>A Z Z) (decompose F)
         _ = _ := by simp only [map_add,LinearMap.add_apply,sym T X];ring
  rw [N,de,hSS]
  linarith only [elim,ht,hST]

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.LinearChamber
