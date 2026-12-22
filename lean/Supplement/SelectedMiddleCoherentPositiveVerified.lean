module

public import Supplement.SelectedMiddleCoherentForms
public import Supplement.SelectedMiddleL20TiltPositiveVerified

/-! The complete positive chamber bound for the terminal coherent record.
Combining it with the six individual intervals leaves only the seven
signed lower chamber estimates and the terminal layer cap. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent
open Sarkozy.Cuts Sarkozy.L20Cap Sarkozy.Recentering Sarkozy.PositiveRoots Sarkozy.Labellings
open Sarkozy.PartV Sarkozy.PartV.CoherentDictionary
variable {p : ℕ} [Fact p.Prime] [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

omit [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))] in
theorem physical_weight (x y : Full p) :
    weight p .coherent (cut.glue (physical x) (physical y))=W x y := by
  rw [glue_dictionary]
  simp only [weight,coherentWeight,W,H,eta,t,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one]

theorem mass_identity (h3 : p%4=3) (hn : (injLabellings (ZMod p) cut.G).Nonempty)
    (h6 : 6 ≤ Fintype.card (ZMod p)) :
    M h6=Z0 h6*(graphLaw cut.G hn).expect (weight p .coherent) := by
  rw [M,←kmass_eq_kernelForm,←weighted_mass h3 hn h6]
  apply congrArg (kmass (halfLaw h6)); funext x y
  rw [physical_weight]; rfl

omit [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))] in
theorem upper_850 (hp : 2^45 ≤ p) (h3 : p%4=3) (w : Target.Weil) (ao : Target.AhlgrenOno)
    (four : Target.FourCycle) (hn : (injLabellings (ZMod p) cut.G).Nonempty) (f : (Half→ZMod p)→ℝ) :
    kernelForm (cut.halfLaw hn) (cut.halfLaw hn) (BlockInputs.wKer cut hn (weight p .coherent)) f f ≤
      (1+850/(p:ℝ))*nrm (cut.halfLaw hn) f^2 := by
  let _ := coreT_nonempty (JointRows.PaleyGauss.chi_neg_one h3) (by rw [ZMod.ringChar_zmod_n]; omega)
    (by rw [ZMod.card]; omega)
  let _ : Nonempty (PairT (ZMod p)) := pairT_nonempty
  have h6 : 6 ≤ Fintype.card (ZMod p) := by rw [ZMod.card]; omega
  let μ := halfLaw (F:=ZMod p) h6
  let K := normalizedK (p:=p) h6
  have Hm := mass_lower hp h3 (weilBound_of_target w p (by omega)) ao four h6
  have Mp : 0<M (p:=p) h6 := lt_of_lt_of_le (by norm_num : (0:ℝ)<148/100) Hm
  have sym := kernelForm_symm μ K (fun x y => by dsimp only [K,normalizedK,num]; rw [K0_symm y x,W_sym y x])
  have mass : kernelForm μ μ K (fun _ => 1) (fun _ => 1)=1 := by
    change kernelForm μ μ (fun x y => num x y/M h6) (fun _ => 1) (fun _ => 1)=1
    rw [Layer.kernelForm_div_const]; exact div_self Mp.ne'
  have cap := envelope_upper μ (kernelForm μ μ K) sym mass (e:=29*rad p) (β:=1/100) (by norm_num)
    (mixed hp h3 w ao four h6) (centered hp h3 w ao four h6) (f ∘ physical)
  rw [weighted_form h3 hn h6,norm hn h6]
  simp only [physical_weight,←mass_identity h3 hn h6]
  apply cap.trans
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply add_le_add_right
  have e : (29*rad p)^2/(1-(1/100:ℝ))=(84100/99)*rad p^2 := by ring
  rw [e,←rad_sq,div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

omit [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))] in
theorem selected (hp : pieceStart 32 ≤ p) (h3 : p%4=3) (w : Target.Weil) (ao : Target.AhlgrenOno)
    (four : Target.FourCycle) (hn : (injLabellings (ZMod p) cut.G).Nonempty) (f : (Half→ZMod p)→ℝ) :
    kernelForm (cut.halfLaw hn) (cut.halfLaw hn) (BlockInputs.wKer cut hn (weight p (Selected.root 32))) f f ≤
      (1+((params 32 .chamber).B:ℝ)/p)*nrm (cut.halfLaw hn) f^2 := by
  have P : pieceStart 32=2^45 := by decide +kernel
  have root : Selected.root 32=.coherent := by rfl
  have b : 850 ≤ (params 32 .chamber).B := by decide +kernel
  rw [root]
  apply (upper_850 (P ▸ hp) h3 w ao four hn f).trans
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply add_le_add_right
  exact div_le_div_of_nonneg_right (by exact_mod_cast b) (Nat.cast_nonneg p)

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent

namespace Sarkozy.RecordInduction.MiddleRoot
open Sarkozy.PartV Sarkozy.Labellings Sarkozy.Cuts Sarkozy.Recentering
open Tilt.Resummed (piece)

/-- The physical lower chamber side of the final coherent prime row. -/
def CoherentChamberLower (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (hn : (injLabellings (ZMod p) L20.cut.G).Nonempty) (f : (L20.Half→ZMod p)→ℝ),
    -(((params 32 .chamber).g:ℝ)*(Real.sqrt p)⁻¹)*nrm (L20.cut.halfLaw hn) f^2 ≤
      kernelForm (L20.cut.halfLaw hn) (L20.cut.halfLaw hn) (BlockInputs.wKer L20.cut hn (weight p (Selected.root 32))) f f

structure NegativeChamberCoherentLayerEstimates : Prop where
  individual : ∀ (j : Fin 6) (p : ℕ) [Fact p.Prime], p%4=3 → pieceStart (piece j) ≤ p →
    p<pieceStop (piece j) → L20.Tilted.SelectedPrice.SoftLower j p
  coherentChamber : ∀ (p : ℕ) [Fact p.Prime], p%4=3 → pieceStart 32 ≤ p → p<pieceStop 32 → CoherentChamberLower p
  coherentLayer : ∀ (p : ℕ) [Fact p.Prime], p%4=3 → pieceStart 32 ≤ p → p<pieceStop 32 → AtPrime 32 .layer p

theorem individualNegativeCoherentEstimates_of_negativeChamber (w : Target.Weil) (ao : Target.AhlgrenOno)
    (four : Target.FourCycle) (h : NegativeChamberCoherentLayerEstimates) : IndividualNegativeCoherentEstimates where
  negative := h.individual
  coherentChamber p _ h3 hp hs hn f := ⟨h.coherentChamber p h3 hp hs hn f,L20.Tilted.Coherent.selected hp h3 w ao four hn f⟩
  coherentLayer := h.coherentLayer

end Sarkozy.RecordInduction.MiddleRoot
