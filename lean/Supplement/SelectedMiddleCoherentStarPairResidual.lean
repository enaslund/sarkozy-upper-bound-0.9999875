module

public import Supplement.SelectedMiddleCoherentPureRankStar

/-! All rank/star terms in the coherent chamber have signed centered price
at most 670/p. Only the product of the two explicit rectangular star arms
remains in the independent linear-error estimate. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent.Expansion
open Finset Sarkozy.Cuts Sarkozy.Recentering Sarkozy.PositiveRoots Sarkozy.L20Cap Sarkozy.Labellings
open Sarkozy.SpectralC.TwoLabel Sarkozy.PartV.CoherentDictionary Sarkozy.PositiveRoots.CoherentFrame
open Protected.PrivatePin (fullLaw)
variable {p : ℕ} [Fact p.Prime] [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

theorem oriented_rank_star (hp : 2^45≤p) (h3 : p%4=3) (w : WeilBound (ZMod p)) (four : Target.FourCycle)
    (f g : Full p→ℝ) (hf : (fullLaw p).expect f=0) :
    |kernelForm (fullLaw p) (fullLaw p) (scoreTerm (swap rectangleStar rankArm)) f g| ≤
      (335*(p:ℝ)⁻¹)*nrm (fullLaw p) f*nrm (fullLaw p) g := by
  let ν := fullLaw p
  let C := fun S => (if pureCore S then 351 else 17 : ℚ)
  let H := fun S => kernelForm ν ν (traceTerm (swap rectangleStar rankArm) S) f g
  have hA := rectangleStar_norm w h3 (show 2^40≤p by omega)
  have price (sc) (hs : sc∈dictionary39) : |H sc.1| ≤ (C sc.1:ℝ)*((p:ℝ)⁻¹*nrm ν f*nrm ν g) := by
    obtain ⟨_,hT,hpr⟩ := support_classes sc hs
    apply LE.le.trans _ (le_of_eq (show ((C sc.1:ℝ)*(p:ℝ)⁻¹)*nrm ν f*nrm ν g=_ by ring))
    by_cases h : pureCore sc.1=true
    · rw [ite_eq_left h] at hpr
      simp only [C,ite_eq_left h,Rat.cast_ofNat]
      exact pure_rank_star hp h3 w four sc.1 hpr.1 hpr.2.1 hpr.2.2.1 hT f g hf
    · rw [ite_eq_right h] at hpr
      apply (rank_trace hp h3 w rectangleStar (show 0≤(15/2)*rad p by positivity [rad_pos (p:=p)])
        hA sc.1 hT f g (show 0≤(1001/1000)*rad p by positivity [rad_pos (p:=p)]) (pair_raw hp h3 _ hpr.1)).trans
      apply mul_le_mul_of_nonneg_right _ (nrm_nonneg _ _); apply mul_le_mul_of_nonneg_right _ (nrm_nonneg _ _)
      simp only [C,ite_eq_right h,Rat.cast_ofNat,rad_sq]
      calc _ = ((9/4)*(15/2)*(1001/1000)*(1+23*rad p))*rad p^2 := by ring
           _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [rad_small hp]) (sq_nonneg _)
  have E := score_price ν (swap rectangleStar rankArm) (fun S => (C S:ℝ)) f g price
  have n : (dictionary39.map (fun sc => |sc.2| * C sc.1)).sum ≤ 335 := by decide +kernel
  have h := (Rat.cast_le (K:=ℝ)).mpr n
  simp only [Rat.cast_list_sum,List.map_map,Function.comp_def,Rat.cast_abs,Rat.cast_mul,Rat.cast_ofNat] at h
  exact E.trans ((mul_le_mul_of_nonneg_right h (by positivity [nrm_nonneg ν f,nrm_nonneg ν g])).trans_eq (by ring))

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent.Expansion

namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent
open Sarkozy.Cuts Sarkozy.Recentering Sarkozy.PositiveRoots Sarkozy.L20Cap Sarkozy.Labellings Sarkozy.PositiveRoots.CoherentFrame
open Protected.PrivatePin (fullLaw)
open Expansion

def StarPairLower (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))] (f : Full p→ℝ), (fullLaw p).expect f=0 →
    -(3782*(p:ℝ)⁻¹)*nrm (fullLaw p) f^2 ≤ kernelForm (fullLaw p) (fullLaw p) (scoreTerm (swap rectangleStar rectangleStar)) f f

theorem star_of_pair {p : ℕ} [Fact p.Prime] (hp : 2^45≤p) (h3 : p%4=3) (w : WeilBound (ZMod p)) (four : Target.FourCycle)
    (s : StarPairLower p) : StarLower p := by
  intro c b f hf
  let ν := fullLaw p
  let A := scoreTerm (swap (p:=p) rectangleStar rankArm)
  let B := scoreTerm (swap (p:=p) rectangleStar rectangleStar)
  have e : scoreTerm starOnly=fun x y : Full p => A x y+A y x+B x y := by
    funext x y; dsimp only [A,B,starOnly,scoreTerm,swap]; rw [H_sym y x]; ring
  rw [e,Layer.kernelForm_add_kernel,Layer.kernelForm_add_kernel,kernelForm_transpose ν ν A f f]
  have L := (abs_le.mp (oriented_rank_star hp h3 w four f f hf)).1
  have P := s f hf
  change _ ≤ kernelForm ν ν A f f at L
  change _ ≤ kernelForm ν ν B f f at P
  change _ ≤ kernelForm ν ν A f f+kernelForm ν ν A f f+kernelForm ν ν B f f
  linarith only [L,P]

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent

namespace Sarkozy.RecordInduction.MiddleRoot
open Sarkozy.PartV
open Tilt.Resummed (piece)

structure StarPairCoherentLayerEstimates : Prop where
  individual : ∀ (j : Fin 6) (p : ℕ) [Fact p.Prime], p%4=3 → pieceStart (piece j) ≤ p →
    p<pieceStop (piece j) → L20.Tilted.SelectedPrice.SoftLower j p
  coherentPair : ∀ (p : ℕ) [Fact p.Prime], p%4=3 → pieceStart 32 ≤ p → p<pieceStop 32 →
    L20.Tilted.Coherent.StarPairLower p
  coherentLayer : ∀ (p : ℕ) [Fact p.Prime], p%4=3 → pieceStart 32 ≤ p → p<pieceStop 32 → AtPrime 32 .layer p

theorem star_of_starPair (w : Target.Weil) (four : Target.FourCycle) (h : StarPairCoherentLayerEstimates) :
    StarCoherentLayerEstimates where
  individual := h.individual
  coherentStar p _ h3 hp hs := L20.Tilted.Coherent.star_of_pair ((show pieceStart 32=2^45 by decide +kernel) ▸ hp) h3
    (Sarkozy.Labellings.weilBound_of_target w p (by omega)) four (h.coherentPair p h3 hp hs)
  coherentLayer := h.coherentLayer

end Sarkozy.RecordInduction.MiddleRoot
