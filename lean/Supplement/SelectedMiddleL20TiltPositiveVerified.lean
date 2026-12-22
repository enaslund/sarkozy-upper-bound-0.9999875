module

public import Supplement.SelectedMiddleL20TiltPositiveForms
public import Supplement.SelectedMiddleTiltedIndependent

/-! The positive chamber bounds on all six individual-square intervals.
The ordered-pair estimates, the actual injective law, and the six published
rational B gates are all used in the selected-cut theorem. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Positive
open Sarkozy.Cuts Sarkozy.L20Cap Sarkozy.Recentering Sarkozy.PositiveRoots Sarkozy.Labellings Sarkozy.PartV
open Tilt.Resummed (piece coefficient Q radius)
open SelectedPrice (weightMass)
variable {p : ℕ} [Fact p.Prime]

theorem selected (j : Fin 6) (hp : pieceStart (piece j) ≤ p) (h3 : p%4=3) (w : Target.Weil)
    (ao : Target.AhlgrenOno) (four : Target.FourCycle) (hn : (injLabellings (ZMod p) cut.G).Nonempty)
    (f : (Half→ZMod p)→ℝ) :
    kernelForm (cut.halfLaw hn) (cut.halfLaw hn) (BlockInputs.wKer cut hn (weight p (Selected.root (piece j)))) f f  ≤ 
      (1+((params (piece j) .chamber).B:ℝ)/p)*nrm (cut.halfLaw hn) f^2 := by
  obtain ⟨ht,hQ,hR,hR0,hD,hZ0,hM,hc,hC,hB⟩ := checks j
  have hp30 := (Tilt.individual_parameters _ (Tilt.Resummed.selected_root j)).2.2.trans hp
  let _ := coreT_nonempty (JointRows.PaleyGauss.chi_neg_one h3) (by rw [ZMod.ringChar_zmod_n]; omega)
    (by rw [ZMod.card]; omega)
  let _ : Nonempty (PairT (ZMod p)) := pairT_nonempty
  have h6 : 6 ≤ Fintype.card (ZMod p) := by rw [ZMod.card]; omega
  let μ := halfLaw (F:=ZMod p) h6
  let m := (graphLaw cut.G hn).expect (individualWeight p (coefficient j))
  let Z := Z0 (F:=ZMod p) h6
  let t : ℝ := coefficient j
  let q : ℝ := Q j
  let R : ℝ := radius j
  let r := (Real.sqrt (p:ℝ))⁻¹
  let c := centeredCoefficient q R t
  let e := rowCoefficient q R t
  let K (x y : Full p) := num t x y/(Z*m)
  have d := Protected.Features.Schur.Uniform.primeRange (show 2^24 ≤ p by omega)
  obtain ⟨hq,hrR⟩ := Tilt.Resummed.ranges j hp
  rw [one_div] at hq hrR
  have ht' : 0 ≤ t := by dsimp only [t]; exact_mod_cast ht
  have hR0' : R ≤ 1/4096 := by
    have T : (radius j:ℝ) ≤ ((1/4096:ℚ):ℝ) := by exact_mod_cast hR0
    norm_num at T ⊢; exact T
  have hZ0' : 0<1-70*q := by dsimp only [q]; exact_mod_cast hZ0
  have hM' : 0<weightMass q t := by dsimp only [q,t]; unfold weightMass at *; exact_mod_cast hM
  have hZ : 1-70*q ≤ Z := by
    have H := uniform_floor (show 2^24 ≤ p by omega) h3 ao h6
    rw [div_eq_mul_inv] at H
    exact (sub_le_sub_left (mul_le_mul_of_nonneg_left hq (by norm_num : (0:ℝ) ≤ 70)) _).trans H
  have hm : weightMass q t ≤ m := tiltMass_floor j hp h3 (weilBound_of_target w p (by omega)) hn
  have Zm0 : 0<Z*m := mul_pos (hZ0'.trans_le hZ) (hM'.trans_le hm)
  have hc' : 0 ≤ c := by dsimp only [c,q,R,t]; unfold centeredCoefficient weightMass at *; exact_mod_cast hc
  have hC' : R*c<1 := by dsimp only [c,q,R,t]; unfold centeredCoefficient weightMass at *; exact_mod_cast hC
  have hB' : e^2/(1-R*c) ≤ ((params (piece j) .chamber).B:ℝ) := by
    have T : (positivePrice j:ℝ) ≤ ((params (piece j) .chamber).B:ℝ) := by exact_mod_cast hB
    dsimp only [positivePrice,rowCoefficient,centeredCoefficient,weightMass,Completions.Midpoint.amplitude] at T
    push_cast at T
    exact T
  have hrc : r*c<1 := (mul_le_mul_of_nonneg_right hrR hc').trans_lt hC'
  have symm := kernelForm_symm μ K (fun x y => by dsimp only [K]; rw [num_symm t x y])
  have mass : kernelForm μ μ K (fun _ => 1) (fun _ => 1)=1 := by
    dsimp only [K]; rw [Layer.kernelForm_div_const,num_mass h3 hn h6,div_self Zm0.ne']
  have cap := envelope_upper μ (kernelForm μ μ K) symm mass (e:=r*e) (β:=r*c) hrc
    (fun v hv => mixed hp30 h3 w ao four h6 hrR hR0' ht' hZ0' hZ hM' hm v hv)
    (fun v hv => centered hp30 h3 w ao four h6 hrR ht' hZ0' hZ hM' hm v hv) (f ∘ physical)
  rw [Tilt.Resummed.selected_root j] 
  change kernelForm _ _ (BlockInputs.wKer cut hn (individualWeight p (coefficient j))) f f  ≤  _
  rw [weighted_form h3 hn h6,norm hn h6]
  simp only [individual_weight]
  apply cap.trans
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply add_le_add_right
  have fin := final_scalar d.radius.pos.le hrR hc' hC' hB'
  change _  ≤  ((params (piece j) .chamber).B:ℝ)/(p:ℝ)
  simpa only [r,inv_pow,Real.sq_sqrt (Nat.cast_nonneg p),div_eq_mul_inv] using fin

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Positive

namespace Sarkozy.RecordInduction.MiddleRoot
open Sarkozy.PartV
open Tilt.Resummed (piece)

/-- Six signed independent chamber lower bounds and the two coherent cuts.
All six individual chamber upper estimates follow from the literature inputs. -/
structure IndividualNegativeCoherentEstimates : Prop where
  negative : ∀ (j : Fin 6) (p : ℕ) [Fact p.Prime], p%4=3 → pieceStart (piece j) ≤ p →
    p<pieceStop (piece j) → L20.Tilted.SelectedPrice.SoftLower j p
  coherentChamber : ∀ (p : ℕ) [Fact p.Prime], p%4=3 → pieceStart 32 ≤ p → p<pieceStop 32 → AtPrime 32 .chamber p
  coherentLayer : ∀ (p : ℕ) [Fact p.Prime], p%4=3 → pieceStart 32 ≤ p → p<pieceStop 32 → AtPrime 32 .layer p

theorem tiltedChamberCoherentEstimates_of_individualNegative (w : Target.Weil) (ao : Target.AhlgrenOno)
    (four : Target.FourCycle) (h : IndividualNegativeCoherentEstimates) : TiltedChamberCoherentEstimates where
  coherent := h.coherentLayer
  tilted i p _ hi h3 hp hs := by
    by_cases hc : i=32
    · subst i; exact h.coherentChamber p h3 hp hs
    have h32 : i.val≠32 := fun e => hc (Fin.ext e)
    let j : Fin 6 := ⟨i.val-26,by omega⟩
    have e : piece j=i := Fin.ext (show 26+(i.val-26)=i.val by omega)
    rw [←e] at hp hs ⊢
    intro hn f
    exact ⟨L20.Tilted.SelectedPrice.lower_of_soft j hp h3 w ao four (h.negative j p h3 hp hs) hn f,
      L20.Tilted.Positive.selected j hp h3 w ao four hn f⟩

end Sarkozy.RecordInduction.MiddleRoot
