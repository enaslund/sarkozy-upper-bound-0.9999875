module

public import Supplement.SelectedMiddleL20TiltCubicGate
public import Supplement.SelectedMiddleL20TiltCubicAffine

/-! The remaining physical errors are independent of the six choices of tilt.
There are two core/private comparisons, one mixed compression, and one
centered remainder compression. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.LinearChamber
open Finset Sarkozy.Cuts Sarkozy.L20Cap Sarkozy.Labellings Sarkozy.Recentering Sarkozy.PositiveRoots Sarkozy.PartV
open Protected.PrivatePin (fullLaw)
open Protected.Features Protected.Features.Schur WeightedRectangle
open Tilt.Resummed (piece)
open Sarkozy.SpectralC (rp)

variable {p : ℕ} [Fact p.Prime] [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

noncomputable def rawPairs (u : CoreT (ZMod p)→ℝ) (v : PairT (ZMod p)→ℝ) :=
  let z := fun C=>u C*rmass C
  (kernelForm coreLaw coreLaw (coreCross false) z z+kernelForm coreLaw coreLaw (coreCross true) z z+
    aNorm p^2*kernelForm pairLaw pairLaw pairScoreK v v)/3

noncomputable def oldError (hne : (injLabellings (ZMod p) G6).Nonempty)
    (u : CoreT (ZMod p)→ℝ) (v : PairT (ZMod p)→ℝ) :=
  oldModel u v-ActiveFrame.moduleForm hne 0 u v

noncomputable def pairError (hne : (injLabellings (ZMod p) G6).Nonempty)
    (u : CoreT (ZMod p)→ℝ) (v : PairT (ZMod p)→ℝ) :=
  rawPairs u v-(ActiveFrame.moduleForm hne 1 u v-ActiveFrame.moduleForm hne 0 u v)

theorem protected_residual (j : Fin 6) (hne : (injLabellings (ZMod p) G6).Nonempty)
    (u : CoreT (ZMod p)→ℝ) (v : PairT (ZMod p)→ℝ) :
    protectedModel (SelectedPrice.mixing j) (Tilt.Resummed.coefficient j) u v-baseModel j hne u v=
      (share j:ℝ)*oldError hne u v+2*(Tilt.Resummed.coefficient j:ℝ)*pairError hne u v := by
  have h : (share j:ℝ)*(lambda j:ℝ)=2*(Tilt.Resummed.coefficient j:ℝ) := by
    exact_mod_cast (div_mul_cancel₀ (2*Tilt.Resummed.coefficient j) (cubic_checks j).1.ne')
  unfold oldError pairError protectedModel baseModel oldModel rawPairs
  rw [ActiveFrame.module_affine hne (lambda j)]
  linear_combination (ActiveFrame.moduleForm hne 0 u v-ActiveFrame.moduleForm hne 1 u v)*h

/-- Four explicit analytical estimates on the same physical unweighted prime
law, common to every interpolating row. -/
structure PrimeErrors (p : ℕ) [Fact p.Prime] [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))] : Prop where
  old_lower : ∀ (hn : (injLabellings (ZMod p) G6).Nonempty) u v,
    ip coreLaw rmass u=0 → pairLaw.expect v=0 →
    -631*(p:ℝ)⁻¹*(nrm coreLaw u^2+nrm pairLaw v^2) ≤ oldError hn u v
  pair_lower : ∀ (hn : (injLabellings (ZMod p) G6).Nonempty) u v,
    ip coreLaw rmass u=0 → pairLaw.expect v=0 →
    -9*(p:ℝ)⁻¹*(nrm coreLaw u^2+nrm pairLaw v^2) ≤ pairError hn u v
  mixed_lower : ∀ F : Full p→ℝ,
    -1715*(p:ℝ)⁻¹*nrm (fullLaw p) (H F)*nrm (fullLaw p) (P F) ≤
       kernelForm (fullLaw p) (fullLaw p) linearScore (H F) (P F)
  centered_lower : ∀ F : Full p→ℝ,
    -1715*(p:ℝ)⁻¹*nrm (fullLaw p) (H F)^2 ≤ kernelForm (fullLaw p) (fullLaw p) centeredLinear (H F) (H F)

noncomputable def exactG (j : Fin 6) (p : ℕ) [Fact p.Prime] [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))] :=
  let k : ℝ := share j
  let t : ℝ := Tilt.Resummed.coefficient j
  basePrice j p+(k*631+2*t*9+3*t^2)*(p:ℝ)⁻¹+(4*t/3)*pairCost p

noncomputable def exactB (j : Fin 6) (p : ℕ) :=
  let t : ℝ := Tilt.Resummed.coefficient j
  (2*t*1715+1100*t^2)*(p:ℝ)⁻¹

noncomputable def exactD (j : Fin 6) (p : ℕ) [Fact p.Prime] [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))] :=
  let t : ℝ := Tilt.Resummed.coefficient j
  let τ : ℝ := SelectedPrice.mixing j
  (τ+t^2*PairMeans.sigma p)*rectPrice p^2+exactB j p+headCost (p:=p) τ t ((SelectedPrice.soft j:ℝ)*rp p)

def PrimeGate (j : Fin 6) (p : ℕ) [Fact p.Prime] [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))] :=
  twoBlock (exactG j p) (exactD j p) (exactB j p) ≤ (SelectedPrice.soft j:ℝ)*rp p

omit [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))] in
theorem soft_of_errors (j : Fin 6) (hp : pieceStart (piece j)≤p) (h3 : p%4=3)
    (w : Target.Weil) (ao : Target.AhlgrenOno) (four : Target.FourCycle)
    (errors : ∀ [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))], PrimeErrors p)
    (gate : ∀ [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))], PrimeGate j p) : SelectedPrice.SoftLower j p := by
  apply soft_of_cubic_remainder j hp h3 w ao four
  intro _ _ hn F
  let ν := fullLaw p
  let t : ℝ := Tilt.Resummed.coefficient j
  let τ : ℝ := SelectedPrice.mixing j
  let k : ℝ := share j
  let q := (p:ℝ)⁻¹
  let x := nrm ν (P F)
  let y := nrm ν (H F)
  let b := (SelectedPrice.soft j:ℝ)*rp p
  have hp30 := (Tilt.individual_parameters _ (Tilt.Resummed.selected_root j)).2.2.trans hp
  have ha := point_mass (show 1024≤p by omega) h3 w
  have ht : 0 ≤ t := by dsimp only [t];exact_mod_cast (Tilt.individual_parameters _ (Tilt.Resummed.selected_root j)).1
  have hk : 0 ≤ k := by dsimp only [k];exact_mod_cast (cubic_checks j).2.2.2.2.1
  have hu := u_orthogonal ha F
  have hv := mean_v F
  have hN := lift_norm ha (u F) (v F) hv
  change x^2=_ at hN
  have A := errors.old_lower hn _ _ hu hv
  have B := errors.pair_lower hn _ _ hu hv
  rw [←hN] at A B
  have G := protected_residual j hn (u F) (v F)
  change protectedModel τ t _ _-baseModel j hn _ _=k*_+2*t*_ at G
  have C := errors.mixed_lower F
  have D := errors.centered_lower F
  have S := two_block (exactG j p) (exactD j p) (exactB j p) x y
  have S' := S.trans (mul_le_mul_of_nonneg_right gate (add_nonneg (sq_nonneg x) (sq_nonneg y)))
  have hPH := norm_PH ha F
  change nrm ν (P F+H F)^2=x^2+y^2 at hPH
  have vN : nrm pairLaw (v F)^2≤x^2 := by linarith only [hN,sq_nonneg (nrm coreLaw (u F))]
  have pc : 0≤pairCost p := by unfold pairCost;positivity
  have vP := mul_le_mul_of_nonneg_left vN (show 0≤(4*t/3)*pairCost p by positivity)
  change -b*nrm ν (P F+H F)^2+t^2*(q*(3*x^2+2200*x*y+1100*y^2))+
    headCost (p:=p) τ t b*y^2+basePrice j p*x^2 ≤
    protectedModel τ t (u F) (v F)-(4*t/3)*pairCost p*nrm pairLaw (v F)^2+
    4*t*kernelForm ν ν linearScore (H F) (P F)+2*t*kernelForm ν ν centeredLinear (H F) (H F)-
    (τ+t^2*PairMeans.sigma p)*rectPrice p^2*y^2-baseModel j hn (u F) (v F)
  rw [hPH]
  change -1715*q*y*x≤_ at C
  change -1715*q*y^2≤_ at D
  change (basePrice j p+(k*631+2*t*9+3*t^2)*q+(4*t/3)*pairCost p)*x^2+
    2*((2*t*1715+1100*t^2)*q)*x*y+
    ((τ+t^2*PairMeans.sigma p)*rectPrice p^2+((2*t*1715+1100*t^2)*q)+headCost (p:=p) τ t b)*y^2≤b*(x^2+y^2) at S'
  change -631*q*x^2≤_ at A
  change -9*q*x^2≤_ at B
  linarith only [G,vP,S',mul_le_mul_of_nonneg_left A hk,mul_le_mul_of_nonneg_left B (show 0≤2*t by positivity),
    mul_le_mul_of_nonneg_left C (show 0≤4*t by positivity), mul_le_mul_of_nonneg_left D (show 0≤2*t by positivity)]

omit [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))] in
theorem physical_of_errors (j : Fin 6) (hp : pieceStart (piece j)≤p) (h3 : p%4=3)
    (w : Target.Weil) (ao : Target.AhlgrenOno) (four : Target.FourCycle)
    (errors : ∀ [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))], PrimeErrors p)
    (gate : ∀ [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))], PrimeGate j p) : Lower (piece j) p :=
  SelectedPrice.lower_of_soft j hp h3 w ao four (soft_of_errors j hp h3 w ao four errors gate)

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.LinearChamber
