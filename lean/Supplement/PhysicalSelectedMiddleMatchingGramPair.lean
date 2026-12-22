module

public import Supplement.PhysicalSelectedMiddleMatchingGramExterior

/-! The complete selected matching-pair word on the actual positive Gram
exterior, split before its two sector prices and variance are applied. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.MatchingStar
open Finset Sarkozy.TheoremC Sarkozy.TheoremCBlock Sarkozy.PartV Sarkozy.PartVLaws
  Sarkozy.BlockSpecPaper Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.MainAnchor
  Sarkozy.MainTarget Sarkozy.FirstStagePaper Sarkozy.BlockAnchor Sarkozy.RecordInduction.BlockClosing
  Sarkozy.RecordInduction.Production Sarkozy.Structured Sarkozy.Comparison Sarkozy.ClassData
  Sarkozy.MiddleRefinement Sarkozy.MiddleComparison Sarkozy.EnvelopeSteps Sarkozy.Envelopes
  Sarkozy.RecordExpansion Sarkozy.SignedComponents ChosenMiddle MatchingPair

set_option synthInstance.maxSize 1024
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

theorem jointEnergy_add_right {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (K : SlotMeasure A) (C D : SlotMeasure B) (F : (∀j,pairFam A B j)→ℝ) :
    jointEnergy K (C+D) F=jointEnergy K C F+jointEnergy K D F := by
  simp only [jointEnergy,diagonalIntegral,multilinearIntegral,tensorLaw_pairLaws_apply,
    Sarkozy.EnvelopeSteps.lawDensity_add,mul_add,add_mul,sum_add_distrib]

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A)
variable {G : Refinement (U.toPrefix (hMR:=hMR) (hFour:=hFour) prices).toFamily} {d : LedgerInputs.Channel→ℝ}
  (H : ComplementBounds (I:=(U.toPrefix (hMR:=hMR) (hFour:=hFour) prices).toFamily)
    (prefixOnly (I:=U.toPrefix (hMR:=hMR) (hFour:=hFour) prices) G) d)
local notation "D" => productionData H

theorem gram_pair (L : ℕ) (S : Finset (ScaleAtom L)) (b c : Blk) (s t : Bool) {α β : ℝ} (ha : 0≤α) (hd : 0≤β)
    (Z : SlotMeasure (Label b)) (W : SlotMeasure (Label c)) (hb : Arm hW b s α Z) (hc : Arm hW c t β W)
    (F : (∀j,pairFam (Label b×Label c) (OutsideLabel L S) j)→ℝ) :
    |jointEnergy (binary Z W) (N0Out (D) L S) F| ≤
      (α*β)*(jointEnergy (varianceLaw hW b c s t) (invariantOut U H L S) F+
        (κHQ (classIndex s t):ℝ)*jointEnergy (pairDiagonal hW b c s t) (genericOut U H L S) F)+
      remPolynomial b c α β*jointEnergy (pairDiagonal hW b c s t) (N0Out (D) L S) F := by
  let I:=invariantOut U H L S
  let E:=genericOut U H L S
  have hi:=pair_total hW b c s t ha hd Z W hb hc I I (invariantOut_positive U H L S).bracket_self (invariantOut_moves U H L S) F
  have he:=pair_reflected_total hW b c s t ha hd Z W hb hc E E (genericOut_positive U H L S).bracket_self (genericOut_reflected U H L S) F
  have hO : N0Out (D) L S=I+E := by dsimp only [I,E,genericOut];abel
  rw [hO,jointEnergy_add_right,jointEnergy_add_right]
  exact ((abs_add_le ..).trans (add_le_add hi he)).trans_eq (by ring)

noncomputable abbrev twoBlocks (L : ℕ) (b c : Blk) : Finset (ScaleAtom L) := {.inl (.inr b),.inl (.inr c)}

/-- All four original CP4 orientation words on an actual pair, with the
genuine exterior on the complement of those same two blocks. -/
theorem physical_gram_pair (L : ℕ) (b c : Blk) (i j : Fin 33) (hb : blockSite b=.inl i) (hc : blockSite c=.inl j) :
    let a : ScaleAtom L := .inl (.inr b)
    let e : ScaleAtom L := .inl (.inr c)
    let α:=(meanMatchingResources hW L a).1
    let β:=(meanMatchingResources hW L e).1
    let S:=twoBlocks L b c
    let CL:=(D).CL
    ∃ tagB : Fin 2 ↪ _, ∃tagC : Fin 2 ↪ _,∀s t : Bool,
      CL.D L a (tagB (orientation s)) .skew=diagonal hW b s ∧
      CL.D L e (tagC (orientation t)) .skew=diagonal hW c t ∧
      ∀ F : (∀k,pairFam (Label b×Label c) (OutsideLabel L S) k)→ℝ,
      |jointEnergy (binary (changePart .skew (CL.Δ L a (tagB (orientation s)))) (changePart .skew (CL.Δ L e (tagC (orientation t)))))
         (N0Out (D) L S) F| ≤ (α*β)*(jointEnergy (varianceLaw hW b c s t) (invariantOut U H L S) F+
         (κHQ (classIndex s t):ℝ)*jointEnergy (pairDiagonal hW b c s t) (genericOut U H L S) F)+
         remPolynomial b c α β*jointEnergy (pairDiagonal hW b c s t) (N0Out (D) L S) F := by
  obtain ⟨tb,hB⟩:=selected_arm_brackets U H L b i hb
  obtain ⟨tc,hC⟩:=selected_arm_brackets U H L c j hc
  exact ⟨tb,tc,fun s t=>⟨(hB s).1,(hC t).1,gram_pair U H L (twoBlocks L b c) b c s t
    (meanResources_order hW L (.inl (.inr b))).1 (meanResources_order hW L (.inl (.inr c))).1
    _ _ (hB s).2 (hC t).2⟩⟩

end Sarkozy.RecordInduction.Selected.Repair.MatchingStar
