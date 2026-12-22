module

public import Supplement.SelectedMiddleL20TiltReducedBlocks
public import Supplement.SelectedMiddleL20TiltFrameSharp

/-! The six selected cubic orders in the physical core/private model.
Their contribution is removed from the signed remainder test. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.LinearChamber
open Finset Sarkozy.Cuts Sarkozy.L20Cap Sarkozy.Labellings Sarkozy.Recentering Sarkozy.PositiveRoots
open Protected.PrivatePin (fullLaw)
open Protected.Features Protected.Features.Schur WeightedRectangle
open Tilt.Resummed (piece)
open Sarkozy.SpectralC (rp)
open Sarkozy.PartV

def lambda : Fin 6 → ℚ := ![6,6,4,3,2,1]

def cubicRoot (j : Fin 6) : ℚ := (![53773223552,53773223552,54044840573,54200509207,54371976507,
  54561614538] : Fin 6 → ℚ) j / 10000000000

def share (j : Fin 6) := 2*Tilt.Resummed.coefficient j/lambda j

theorem cubic_checks : ∀ j : Fin 6, 0<lambda j ∧ (lambda j)^2≤234 ∧ 0<cubicRoot j ∧
    0≤3*(cubicRoot j)^3+lambda j*(cubicRoot j)^2-90*cubicRoot j-26*lambda j ∧ 0 ≤ share j ∧
    share j≤SelectedPrice.mixing j+(Tilt.Resummed.coefficient j)^2*(1-4*Tilt.Resummed.Q j) := by decide +kernel

variable {p : ℕ} [Fact p.Prime] [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

noncomputable def oldModel (u : CoreT (ZMod p)→ℝ) (v : PairT (ZMod p)→ℝ) :=
  2*aNorm p*ip coreLaw u (recOp pairLaw Rk v)

noncomputable def baseModel (j : Fin 6) (hne : (injLabellings (ZMod p) G6).Nonempty)
    (u : CoreT (ZMod p)→ℝ) (v : PairT (ZMod p)→ℝ) :=
  let s := PairMeans.coefficientAt p (SelectedPrice.mixing j) (Tilt.Resummed.coefficient j)
  (s-share j)*oldModel u v+(share j:ℝ)*ActiveFrame.moduleForm hne (lambda j) u v

noncomputable def basePrice (j : Fin 6) (p : ℕ) [Fact p.Prime] [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))] :=
  let s := PairMeans.coefficientAt p (SelectedPrice.mixing j) (Tilt.Resummed.coefficient j)
  (s-share j)*aNorm p*rectPrice p+(share j:ℝ)*cubicRoot j*rp p*(1+32*rp p)

theorem old_lower (hp : 2^24≤p) (h3 : p%4=3) (w : Target.Weil) (four : Target.FourCycle)
    (u : CoreT (ZMod p)→ℝ) (v : PairT (ZMod p)→ℝ) (hv : pairLaw.expect v=0) :
    -(aNorm p*rectPrice p)*(nrm coreLaw u^2+nrm pairLaw v^2)≤oldModel u v := by
  have e : recOp pairLaw Rk v=recOp pairLaw Rc v := by
    funext C
    rw [recOp_Rk_split,hv,mul_zero,add_zero,show center pairLaw v=v from funext (fun b=>by simp [center,hv])]
  have h := (abs_ip_le coreLaw u (recOp pairLaw Rc v)).trans
    (mul_le_mul_of_nonneg_left (rectangle_bound hp h3 w four v) (nrm_nonneg _ _))
  have a0 : 0≤aNorm p := nrm_nonneg _ _
  have c0 : 0≤rectPrice p := Real.sqrt_nonneg _
  unfold oldModel
  rw [e]
  nlinarith only [mul_le_mul_of_nonneg_left (abs_le.mp h).1 a0,
    mul_nonneg (mul_nonneg a0 c0) (sq_nonneg (nrm coreLaw u-nrm pairLaw v))]

theorem base_lower (j : Fin 6) (hp : pieceStart (piece j)≤p) (h3 : p%4=3) (w : Target.Weil)
    (four : Target.FourCycle) (hne : (injLabellings (ZMod p) G6).Nonempty)
    (u : CoreT (ZMod p)→ℝ) (v : PairT (ZMod p)→ℝ) (hv : pairLaw.expect v=0) :
    -(basePrice j p)*(nrm coreLaw u^2+nrm pairLaw v^2)≤baseModel j hne u v := by
  obtain ⟨hl,hl2,hg,hb,hk,hs⟩ := cubic_checks j
  have h30 := (Tilt.individual_parameters _ (Tilt.Resummed.selected_root j)).2.2.trans hp
  have ht : 0≤(Tilt.Resummed.coefficient j:ℝ) := by exact_mod_cast (Tilt.individual_parameters _ (Tilt.Resummed.selected_root j)).1
  have hk' : 0≤(share j:ℝ) := by exact_mod_cast hk
  have hs' : (share j:ℝ)≤(SelectedPrice.mixing j:ℝ)+(Tilt.Resummed.coefficient j:ℝ)^2*(1-4*(Tilt.Resummed.Q j:ℝ)) := by exact_mod_cast hs
  have b := PairMeans.coefficient_lower (show 2≤p by omega) (SelectedPrice.mixing j) (Tilt.Resummed.coefficient j) ht
  have hn : (share j:ℝ)≤PairMeans.coefficientAt p (SelectedPrice.mixing j) (Tilt.Resummed.coefficient j) := by
    have q := mul_le_mul_of_nonneg_left (Tilt.Resummed.ranges j hp).1 (sq_nonneg (Tilt.Resummed.coefficient j:ℝ))
    simp only [div_eq_mul_inv,one_mul] at q b
    linarith only [hs',q,b]
  have cub := ActiveFrame.sharp_cubic h30 h3 (weilBound_of_target w p (by omega)) hne
    (by exact_mod_cast hl.le : 0≤(lambda j:ℝ)) (by exact_mod_cast hl2)
    (by exact_mod_cast hg : 0<(cubicRoot j:ℝ)) (by exact_mod_cast hb) u v
  have loose : -(cubicRoot j:ℝ)*rp p*(1+32*rp p)*(nrm coreLaw u^2+nrm pairLaw v^2)≤
      ActiveFrame.moduleForm hne (lambda j) u v := by
    have gs : 0≤(cubicRoot j:ℝ) := by exact_mod_cast hg.le
    have nn := mul_nonneg (mul_nonneg gs (sq_nonneg (rp p))) (sq_nonneg (nrm pairLaw v))
    nlinarith only [cub,nn]
  have old := mul_le_mul_of_nonneg_left (old_lower (by omega) h3 w four u v hv) (sub_nonneg.mpr hn)
  unfold baseModel basePrice
  linarith only [old,mul_le_mul_of_nonneg_left loose hk']

/-- Remainder after subtracting the explicit eighteen-coordinate cubic form
and the unused share of the old rectangle. -/
def CubicRemainderLower (j : Fin 6) (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]
    (hne : (injLabellings (ZMod p) G6).Nonempty) (F : Full p→ℝ),
    let τ : ℝ := SelectedPrice.mixing j
    let t : ℝ := Tilt.Resummed.coefficient j
    let b : ℝ := (SelectedPrice.soft j:ℝ)*(Real.sqrt p)⁻¹
    let ν := fullLaw p;
    -b*nrm ν (P F+H F)^2+t^2*squareLoss F+headCost (p:=p) τ t b*nrm ν (H F)^2+
      basePrice j p*nrm ν (P F)^2 ≤ lowerModel τ t F-baseModel j hne (u F) (v F)

omit [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))] in
theorem soft_of_cubic_remainder (j : Fin 6) (hp : pieceStart (piece j)≤p) (h3 : p%4=3)
    (w : Target.Weil) (ao : Target.AhlgrenOno) (four : Target.FourCycle)
    (bound : CubicRemainderLower j p) : SelectedPrice.SoftLower j p := by
  have hp30 := (Tilt.individual_parameters _ (Tilt.Resummed.selected_root j)).2.2.trans hp
  apply soft_of_components j hp30 h3 w ao four
  intro _ _ F
  have h30 := (Tilt.individual_parameters _ (Tilt.Resummed.selected_root j)).2.2.trans hp
  have h6 : 6≤Fintype.card (ZMod p) := by rw [ZMod.card];omega
  let hn := injLabellings_G6_nonempty h6
  have eq := lift_norm (point_mass (show 1024≤p by omega) h3 w) (u F) (v F) (mean_v F)
  change nrm (fullLaw p) (P F)^2=_ at eq
  have b := base_lower j hp h3 w four hn (u F) (v F) (mean_v F)
  rw [←eq] at b
  have rem := bound hn F
  dsimp only at rem ⊢
  linarith only [rem,b]

omit [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))] in
theorem physical_of_cubic_remainder (j : Fin 6) (hp : pieceStart (piece j)≤p) (h3 : p%4=3)
    (w : Target.Weil) (ao : Target.AhlgrenOno) (four : Target.FourCycle)
    (bound : CubicRemainderLower j p) : Lower (piece j) p :=
  SelectedPrice.lower_of_soft j hp h3 w ao four (soft_of_cubic_remainder j hp h3 w ao four bound)

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.LinearChamber
