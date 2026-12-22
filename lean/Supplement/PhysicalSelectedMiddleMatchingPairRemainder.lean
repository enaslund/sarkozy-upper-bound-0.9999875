module

public import Supplement.PhysicalSelectedMiddleMatchingPairBracket

/-! The exact leading/remainder product polynomial for the actual changes on
two matching arms, including arbitrary bracketed external signed factors. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.MatchingStar
open Finset Sarkozy.TheoremC Sarkozy.Envelopes Sarkozy.EnvelopeSteps Sarkozy.PartV Sarkozy.BlockSpecPaper
  Sarkozy.CancellationSteps Sarkozy.MainAnchor Sarkozy.FirstStagePaper MatchingPair

set_option maxRecDepth 8192
set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 1024

private theorem binary_split {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (P Z : SlotMeasure A) (Q W : SlotMeasure B) :
    binary Z W=(binary P Q+binary (Z-P) Q)+(binary P (W-Q)+binary (Z-P) (W-Q)) := by
  have l : Z=P+(Z-P) := by abel
  have r : W=Q+(W-Q) := by abel
  calc binary Z W=binary (P+(Z-P)) (Q+(W-Q)) := congrArg₂ binary l r
       _ = _ := by simp only [binary_add_left,binary_add_right]

noncomputable def remPolynomial (b c : Blk) (α β : ℝ) :=
  (leadPrice b α+remPrice b α)*(leadPrice c β+remPrice c β)-leadPrice b α*leadPrice c β

variable {B : Type} [Fintype B] [DecidableEq B]

theorem pair_remainder (w : Target.Weil) (b c : Blk) (s t : Bool) (α β : ℝ)
    (Z : SlotMeasure (Label b)) (W : SlotMeasure (Label c)) (hb : Arm w b s α Z) (hc : Arm w c t β W)
    (ON O : SlotMeasure B) (hO : reservedCut.Bracket ON O ON) (G : (∀j,pairFam (Label b×Label c) B j)→ℝ) :
    |jointEnergy (binary Z W) O G-(α*β)*jointEnergy (wordLaw w b c s t 0) O G| ≤
      remPolynomial b c α β*jointEnergy (pairDiagonal w b c s t) ON G := by
  let P:=α • oneLaw w b s
  let Q:=β • oneLaw w c t
  let D:=jointEnergy (pairDiagonal w b c s t) ON G
  let L := jointEnergy (binary (Z-P) Q) O G
  let M := jointEnergy (binary P (W-Q)) O G
  let N := jointEnergy (binary (Z-P) (W-Q)) O G
  have hL : |L|≤(remPrice b α*leadPrice c β)*D := binary_cost w b c s t _ _ hb.rest hc.lead ON O hO G
  have hM : |M|≤(leadPrice b α*remPrice c β)*D := binary_cost w b c s t _ _ hb.lead hc.rest ON O hO G
  have hN : |N|≤(remPrice b α*remPrice c β)*D := binary_cost w b c s t _ _ hb.rest hc.rest ON O hO G
  have hP : jointEnergy (binary P Q) O G=(α*β)*jointEnergy (wordLaw w b c s t 0) O G := by
    simp only [P,Q,binary_smul_left,binary_smul_right,smul_smul,binary_native,energy_smul]
    rw [mul_comm β α]
  rw [binary_split P Z Q W]
  simp only [energy_add,hP]
  change |((α*β)*jointEnergy (wordLaw w b c s t 0) O G+L+(M+N))-(α*β)*jointEnergy (wordLaw w b c s t 0) O G|≤remPolynomial b c α β*D
  rw [show ((α*β)*jointEnergy (wordLaw w b c s t 0) O G+L+(M+N))-(α*β)*jointEnergy (wordLaw w b c s t 0) O G=L+(M+N) by ring]
  calc _ ≤ |L|+(|M|+|N|) := (abs_add_le L (M+N)).trans (add_le_add le_rfl (abs_add_le M N))
       _ ≤ _ := add_le_add hL (add_le_add hM hN)
       _ = _ := by unfold remPolynomial;ring

theorem pair_total (w : Target.Weil) (b c : Blk) (s t : Bool) {α β : ℝ} (ha : 0≤α) (hd : 0≤β)
    (Z : SlotMeasure (Label b)) (W : SlotMeasure (Label c)) (hb : Arm w b s α Z) (hc : Arm w c t β W)
    (ON O : SlotMeasure B) (hO : reservedCut.Bracket ON O ON) (hI : ∀k,slotPush (slotEquiv k) O=O)
    (G : (∀j,pairFam (Label b×Label c) B j)→ℝ) :
    |jointEnergy (binary Z W) O G| ≤
      (α*β)*jointEnergy (varianceLaw w b c s t) ON G+remPolynomial b c α β*jointEnergy (pairDiagonal w b c s t) ON G := by
  let X:=jointEnergy (binary Z W) O G
  let Y:=(α*β)*jointEnergy (wordLaw w b c s t 0) O G
  have hY : |Y|≤(α*β)*jointEnergy (varianceLaw w b c s t) ON G := by
    dsimp only [Y]
    rw [abs_mul,abs_of_nonneg (mul_nonneg ha hd)]
    exact mul_le_mul_of_nonneg_left (native_exterior w b c s t ON O hO hI G) (mul_nonneg ha hd)
  have hR:=pair_remainder w b c s t α β Z W hb hc ON O hO G
  change |X-Y|≤_ at hR
  calc |X|=|Y+(X-Y)| := by ring_nf
       _ ≤ |Y|+|X-Y| := abs_add_le .. 
       _ ≤ _ := add_le_add hY hR

end Sarkozy.RecordInduction.Selected.Repair.MatchingStar
