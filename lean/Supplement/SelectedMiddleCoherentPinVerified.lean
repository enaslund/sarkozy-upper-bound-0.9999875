module

public import Supplement.SelectedMiddleCoherentPinExceptional
public import Supplement.SelectedMiddleCoherentPinPrices
public import Supplement.SelectedMiddleCoherentNegativeGate

/-! The repaired physical coherent chamber's full weighted deletion costs
at most 35000/p. The remaining signed lower estimate is therefore just the
centered, linear interaction with the old accepting soft kernel. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent.Pin
open Finset Sarkozy.Cuts Sarkozy.L20Cap Sarkozy.Recentering Sarkozy.PositiveRoots Sarkozy.Labellings
open Sarkozy.PartV Sarkozy.PartV.CoherentDictionary Sarkozy.Extraction
variable {p : ℕ} [Fact p.Prime]

theorem weighted_row (hp : 2^45≤p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (hn : (injLabellings (ZMod p) G6).Nonempty) (x : Fin 6→ZMod p) (hx : x∈injLabellings (ZMod p) G6) :
    (graphLaw G6 hn).expect (weightedChamberCollision (67/40) (1/100) x) ≤ 35000*(p:ℝ)⁻¹ := by
  let μ := graphLaw G6 hn
  let C := collisionKernel2 D20Z x
  let S := fun y => collisionKernel1 D20Z x y*weight x y
  let D := exceptional x
  have inj {z : Fin 6→ZMod p} (hz : z∈injLabellings (ZMod p) G6) : Function.Injective z :=
    fun i j h => ((mem_injLabellings_iff_feasible G6 z).mp hz).1 i (mem_univ _) j (mem_univ _) h
  have B : μ.expect (weightedChamberCollision (67/40) (1/100) x) ≤ μ.expect (fun y => S y+600*C y+(40*(p:ℝ))*D y) := by
    simp only [μ,coverRow_expect_graphLaw]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    refine sum_le_sum fun y hy => ?_
    have b := multiple_majorant hp w x y (inj hy)
    unfold weightedChamberCollision; rw [collisionKernelColl_eq,add_mul]
    change _*weight x y+_*weight x y ≤ S y+600*C y+(40*(p:ℝ))*D y
    dsimp only [S,C,D]; linarith only [b]
  have A := single_row hp h3 w hn x hx
  have V := single_price (by omega : 2^24≤p) h3 (toHalf x hx) ((labels_mem _).mp (by rwa [labels_toHalf]))
  rw [labels_toHalf] at V
  have H := A.trans V
  have G := multiple_row (by omega : 2^24≤p) h3 w hn x hx
  have E := (mul_le_mul_of_nonneg_left (exceptional_row hp h3 hn x (inj hx)) (show 0≤40*(p:ℝ) by positivity)).trans (exceptional_price hp)
  apply B.trans
  simp only [FiniteLaw.expect_add,FiniteLaw.expect_const_mul]
  change (graphLaw G6 hn).expect S+600*(graphLaw G6 hn).expect C+(40*(p:ℝ))*(graphLaw G6 hn).expect D ≤ _
  change μ.expect S ≤ _ at H
  change μ.expect C ≤ _ at G
  change (40*(p:ℝ))*μ.expect D ≤ _ at E
  change μ.expect S+600*μ.expect C+(40*(p:ℝ))*μ.expect D ≤ _
  linarith only [H,G,E,show 0≤(p:ℝ)⁻¹ by positivity]

variable [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

theorem weighted_collision (hp : 2^45≤p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (h6 : 6 ≤ Fintype.card (ZMod p)) (f : Full p→ℝ) :
    |kernelForm (halfLaw h6) (halfLaw h6) weightedColl f f| ≤ (35000*(p:ℝ)⁻¹)*nrm (halfLaw h6) f^2 := by
  let μ := halfLaw (F:=ZMod p) h6
  apply L20Cap.schur_test μ weightedColl (fun x y => show 0≤collK x y*W x y from mul_nonneg
    (collK_nonneg (JointRows.PaleyGauss.chi_neg_one h3) x y) (by unfold W; positivity))
    (fun x y => by unfold weightedColl; rw [W_sym x y,coll_sym x y])
  intro x hx
  have hx' : Avoid x := by by_contra e; exact (ne_of_gt hx) (halfLaw_weight_off h6 e)
  let hn := injLabellings_G6_nonempty h6
  have b := weighted_row hp h3 w hn (labels x) ((labels_mem x).mpr hx')
  rw [graphLaw_eq_halfLaw h6 hn] at b
  apply LE.le.trans _ b
  apply le_of_eq; apply μ.expect_congr; intro y
  rw [weightedColl,weightedChamberCollision,collK_eq (JointRows.PaleyGauss.chi_neg_one h3),collisionKernelColl_eq]
  congr 1
  simp only [W,H,coherentWeight,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one]

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent.Pin

namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent
open Finset Sarkozy.Cuts Sarkozy.L20Cap Sarkozy.Recentering Sarkozy.PositiveRoots Sarkozy.Labellings
open Sarkozy.PartV
open Protected.PrivatePin (fullLaw)
variable {p : ℕ} [Fact p.Prime]

/-- One signed half of the independent-rectangle linear error lemma
in Section 20b, before conditioning either of the two half vectors. -/
def LinearLower (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]
    (f : Full p→ℝ), (fullLaw p).expect f=0 →
    -(12500*(p:ℝ)⁻¹)*nrm (fullLaw p) f^2 ≤ kernelForm (fullLaw p) (fullLaw p) linearError f f

theorem charged_of_linear (hp : 2^45≤p) (h3 : p%4=3) (w : WeilBound (ZMod p)) (h : LinearLower p) :
    ChargedLower p := by
  intro c b h6 f hf
  let ν := fullLaw p
  let μ := halfLaw (F:=ZMod p) h6
  let F := Conditioning.lift Avoid f
  let P := prob ν Avoid
  have pos : 0<P := hP_pos h6
  have rs := rad_small hp
  have Pmin := avoid_floor (show 2^30≤p by omega) (p:=p)
  rw [rad_sq] at Pmin
  have bound : 99999/100000≤P := by
    change 1-9*rad p^2 ≤ P at Pmin
    nlinarith only [Pmin,rs,mul_le_mul_of_nonneg_right rs (rad_pos (p:=p)).le]
  have cent : ν.expect F=0 := by
    change (condLaw ν Avoid pos).expect f=0 at hf
    rw [condLaw_expect] at hf
    exact (mul_eq_zero.mp hf).resolve_left (inv_ne_zero pos.ne')
  have k := h F cent
  have n := pow_le_pow_left₀ (nrm_nonneg ν F) (Conditioning.lift_norm ν Avoid pos f) 2
  have lower : -(12501*(p:ℝ)⁻¹)*nrm μ f^2 ≤ kernelForm μ μ linearError f f := by
    rw [show kernelForm μ μ linearError f f=_ from Conditioning.form ν Avoid pos linearError f f,le_div_iff₀ (sq_pos_of_pos pos)]
    have price : (12500:ℝ) ≤ 12501*P^2 := by
      have b := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 99999/100000) bound 2
      norm_num at b; linarith only [b]
    have q : 0≤(p:ℝ)⁻¹ := by positivity
    have z := mul_le_mul_of_nonneg_right price (mul_nonneg q (sq_nonneg (nrm μ f)))
    change nrm ν F^2 ≤ nrm μ f^2 at n
    have m := mul_le_mul_of_nonneg_left n (show 0≤12500*(p:ℝ)⁻¹ by positivity)
    change _ ≤ kernelForm ν ν linearError F F
    apply LE.le.trans _ k
    change _ ≤ -(12500*(p:ℝ)⁻¹)*nrm ν F^2
    linarith only [z,m]
  have u := (abs_le.mp (Pin.weighted_collision hp h3 w h6 f)).2
  have e : chargedError (p:=p)=fun x y => (2*t)*linearError x y+(-1)*weightedColl x y+0*(1:ℝ) := by
    funext x y; unfold chargedError; ring
  rw [e,kernelForm_add3]
  have pp : 0≤(p:ℝ)⁻¹*nrm μ f^2 := by positivity
  have lb := mul_le_mul_of_nonneg_left lower (show 0≤2*t by norm_num [t])
  change _ ≤ (2*t)*kernelForm μ μ linearError f f+-1*kernelForm μ μ weightedColl f f+_ 
  dsimp only [t] at lb ⊢
  change _ ≤ (35000*(p:ℝ)⁻¹)*nrm μ f^2 at u
  linarith only [lb,u,pp]

theorem chamberLower_of_linear (hp : pieceStart 32 ≤ p) (h3 : p%4=3) (w : Target.Weil) (ao : Target.AhlgrenOno)
    (four : Target.FourCycle) (h : LinearLower p) : CoherentChamberLower p := by
  have P : pieceStart 32=2^45 := by decide +kernel
  exact selected_lower hp h3 w ao four (charged_of_linear (P ▸ hp) h3 (weilBound_of_target w p (by rw [P] at hp; omega)) h)

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent

namespace Sarkozy.RecordInduction.MiddleRoot
open Sarkozy.PartV
open Tilt.Resummed (piece)

/-- The selected middle roots after proving both coherent chamber collision
and covariance estimates. Only the linear soft-kernel interaction is used
for the chamber of the final record. -/
structure IndependentLinearCoherentLayerEstimates : Prop where
  individual : ∀ (j : Fin 6) (p : ℕ) [Fact p.Prime], p%4=3 → pieceStart (piece j) ≤ p →
    p<pieceStop (piece j) → L20.Tilted.SelectedPrice.SoftLower j p
  coherentLinear : ∀ (p : ℕ) [Fact p.Prime], p%4=3 → pieceStart 32 ≤ p → p<pieceStop 32 →
    L20.Tilted.Coherent.LinearLower p
  coherentLayer : ∀ (p : ℕ) [Fact p.Prime], p%4=3 → pieceStart 32 ≤ p → p<pieceStop 32 → AtPrime 32 .layer p

theorem negativeChamber_of_independentLinear (w : Target.Weil) (ao : Target.AhlgrenOno)
    (four : Target.FourCycle) (h : IndependentLinearCoherentLayerEstimates) : NegativeChamberCoherentLayerEstimates where
  individual := h.individual
  coherentChamber p _ h3 hp hs := L20.Tilted.Coherent.chamberLower_of_linear hp h3 w ao four (h.coherentLinear p h3 hp hs)
  coherentLayer := h.coherentLayer

end Sarkozy.RecordInduction.MiddleRoot
