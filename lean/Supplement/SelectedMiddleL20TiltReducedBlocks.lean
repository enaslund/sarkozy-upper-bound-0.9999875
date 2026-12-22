module

public import Supplement.SelectedMiddleL20TiltProtectedCompression
public import Supplement.SelectedMiddleL20TiltRemainderBlocks

/-! The residual linear chamber condition can be tested directly using one
protected core/pair model, its coupling to the remainder, and the genuinely
doubly centered remainder. All unweighted couplings and square errors are paid. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.LinearChamber
open Finset Sarkozy.PartV Sarkozy.Cuts Sarkozy.L20Cap Sarkozy.Labellings Sarkozy.Recentering Sarkozy.PositiveRoots
open Protected.PrivatePin (fullLaw)
open Protected.Features Protected.Features.Schur WeightedRectangle
open Tilt.Resummed (piece)

variable {p : ℕ} [Fact p.Prime] [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

/-- Concrete scalar expression on the independent physical core and pair. -/
noncomputable def lowerModel (τ t : ℝ) (F : Full p→ℝ) :=
  let ν := fullLaw p
  let x := P F
  let y := H F
  protectedModel τ t (u F) (v F)-(4*t/3)*pairCost p*nrm pairLaw (v F)^2+
    4*t*kernelForm ν ν linearScore y x+2*t*kernelForm ν ν centeredLinear y y-
    (τ+t^2*PairMeans.sigma p)*rectPrice p^2*nrm ν y^2

theorem lower_model (hp : 2^30≤p) (h3 : p%4=3) (w : Target.Weil) (four : Target.FourCycle)
    (τ t : ℝ) (hτ : 0≤τ) (ht : 0≤t) (F : Full p→ℝ) :
    lowerModel τ t F ≤ kernelForm (fullLaw p) (fullLaw p) (linearKernel τ t) (P F+H F) (P F+H F) := by
  let ν := fullLaw p
  let A := kernelForm ν ν
  let X := P F
  let Y := H F
  let s := τ+t^2*PairMeans.sigma p
  have ha := point_mass (show 1024≤p by omega) h3 w
  have σ0 : 0≤PairMeans.sigma p := by
    have e : (1:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    have D : 0<1-1/(p:ℝ) := sub_pos.mpr ((div_lt_one (by positivity)).mpr e)
    unfold PairMeans.sigma;positivity
  have s0 : 0 ≤ s := add_nonneg hτ (mul_nonneg (sq_nonneg _) σ0)
  have b := protected_compression hp h3 w four τ t ht (u F) (v F) (u_orthogonal ha F) (mean_v F)
  change protectedModel τ t (u F) (v F)-_≤A (linearKernel τ t) X X at b
  have e (f g : Full p→ℝ) : A (linearKernel τ t) f g=s*A Ksoft f g+2*t*A linearScore f g := by
    change kernelForm ν ν (fun x y=>s*Ksoft x y+(2*t)*linearScore x y) f g=_
    rw [Layer.kernelForm_add_kernel,kernelForm_smul,kernelForm_smul]
  have sy : A (linearKernel τ t) X Y=A (linearKernel τ t) Y X := by
    apply kernelForm_symm_of
    intro x y;unfold linearKernel;rw [score_symm x y,show Ksoft x y=Ksoft y x by unfold Ksoft;ring]
  have old := (abs_le.mp (rectangle_H_H h3 (show 2^24≤p by omega) w four F F)).1
  have oldH : -(rectPrice p^2*nrm ν Y^2)≤A Ksoft Y Y := by apply le_of_eq_of_le _ old;ring
  have oldP : A Ksoft Y X=0 := rectangle_P_H ha h3 F F
  have newH : A linearScore Y Y=A centeredLinear Y Y := linear_H_H ha F F
  change protectedModel τ t (u F) (v F)-(4*t/3)*pairCost p*nrm pairLaw (v F)^2+
    4*t*A linearScore Y X+2*t*A centeredLinear Y Y-s*rectPrice p^2*nrm ν Y^2 ≤ A (linearKernel τ t) (X+Y) (X+Y)
  simp only [map_add,LinearMap.add_apply,sy,e Y X,e Y Y,oldP,newH,mul_zero,zero_add]
  linarith only [b,mul_le_mul_of_nonneg_left oldH s0]

/-- One remaining signed estimate per row, expressed in the physical coordinates. -/
def ComponentLower (j : Fin 6) (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))] (F : Full p→ℝ),
    let τ : ℝ := SelectedPrice.mixing j
    let t : ℝ := Tilt.Resummed.coefficient j
    let b : ℝ := (SelectedPrice.soft j:ℝ)*(Real.sqrt p)⁻¹
    let ν := fullLaw p;
    -b*nrm ν (P F+H F)^2+t^2*squareLoss F+headCost (p:=p) τ t b*nrm ν (H F)^2 ≤ lowerModel τ t F

omit [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))] in
theorem soft_of_components (j : Fin 6) (hp : 2^30≤p) (h3 : p%4=3) (w : Target.Weil) (ao : Target.AhlgrenOno)
    (four : Target.FourCycle) (bound : ComponentLower j p) : SelectedPrice.SoftLower j p := by
  apply soft_of_perp j hp h3 w ao four
  intro _ _ F
  exact (bound F).trans (lower_model hp h3 w four _ _ (by exact_mod_cast (SelectedPrice.checks j).1)
    (by exact_mod_cast (Tilt.individual_parameters _ (Tilt.Resummed.selected_root j)).1) F)

omit [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))] in
theorem physical_of_components (j : Fin 6) (hp : pieceStart (piece j)≤p) (h3 : p%4=3) (w : Target.Weil)
    (ao : Target.AhlgrenOno) (four : Target.FourCycle) (bound : ComponentLower j p) : Lower (piece j) p := by
  have hp30 := (Tilt.individual_parameters _ (Tilt.Resummed.selected_root j)).2.2.trans hp
  exact SelectedPrice.lower_of_soft j hp h3 w ao four (soft_of_components j hp30 h3 w ao four bound)

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.LinearChamber
