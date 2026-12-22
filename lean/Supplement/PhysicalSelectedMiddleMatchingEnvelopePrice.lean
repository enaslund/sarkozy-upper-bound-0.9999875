module

public import Supplement.PhysicalSelectedMiddleMatchingEnvelopeAverage
public import Supplement.PhysicalSelectedMiddleMatchingGramPair

/-! Replacement of the *actual* signed exterior for an EE₂ word leaves
one scalar difference of the certified *unaveraged positive* envelope
on the two physical Gram backgrounds. -/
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

private theorem energy_below {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]
    {K M : SlotMeasure X} {O : SlotMeasure E} (h : reservedCut.Below K M) (hO : reservedCut.Positive O)
    (F : (∀k,pairFam X E k)→ℝ) : jointEnergy K O F≤jointEnergy M O F := by
  have he:=jointEnergyL_nonneg reservedCut hO F h
  change 0≤jointEnergyL O F (M-K) at he
  exact sub_nonneg.mp ((map_sub (jointEnergyL O F) M K) ▸ he)

theorem raw_envelope (w : Target.Weil) (b c : Blk) (s t : Bool) {α β : ℝ} (ha : 0≤α) (hd : 0≤β)
    (Z : SlotMeasure (Label b)) (W : SlotMeasure (Label c)) (hb : Arm w b s α Z) (hc : Arm w c t β W)
    {E : Type} [Fintype E] [DecidableEq E] (ON O : SlotMeasure E) (hO : reservedCut.Bracket ON O ON)
    (F : (∀k,pairFam (Label b×Label c) E k)→ℝ) :
    |jointEnergy (binary Z W) O F| ≤ (α*β)*jointEnergy (placedEnvelope w b c s t (weight s t)) ON F+
      remPolynomial b c α β*jointEnergy (pairDiagonal w b c s t) ON F := by
  let X:=jointEnergy (binary Z W) O F
  let Y:=(α*β)*jointEnergy (wordLaw w b c s t 0) O F
  have hy : |Y|≤(α*β)*jointEnergy (placedEnvelope w b c s t (weight s t)) ON F := by
    dsimp only [Y]
    rw [abs_mul,abs_of_nonneg (mul_nonneg ha hd)]
    exact mul_le_mul_of_nonneg_left (jointEnergy_P5 reservedCut hO F (unaveraged_order w b c s t).1 (unaveraged_order w b c s t).2) (mul_nonneg ha hd)
  have hr:=pair_remainder w b c s t α β Z W hb hc ON O hO F
  change |X-Y|≤_ at hr
  calc |X|=|Y+(X-Y)| := by ring_nf
       _≤|Y|+|X-Y| := abs_add_le .. 
       _≤_ := add_le_add hy hr

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A)
variable {G : Refinement (U.toPrefix (hMR:=hMR) (hFour:=hFour) prices).toFamily} {d : LedgerInputs.Channel→ℝ}
  (H : ComplementBounds (I:=(U.toPrefix (hMR:=hMR) (hFour:=hFour) prices).toFamily)
    (prefixOnly (I:=U.toPrefix (hMR:=hMR) (hFour:=hFour) prices) G) d)
local notation "D" => productionData H

theorem positive_envelope (L : ℕ) (S : Finset (ScaleAtom L)) (b c : Blk) (s t : Bool)
    (F : (∀k,pairFam (Label b×Label c) (OutsideLabel L S) k)→ℝ) :
    jointEnergy (placedEnvelope hW b c s t (weight s t)) (N0Out (D) L S) F≤
      jointEnergy (varianceLaw hW b c s t) (invariantOut U H L S) F+
      (κHQ (classIndex s t):ℝ)*jointEnergy (pairDiagonal hW b c s t) (genericOut U H L S) F := by
  let I:=invariantOut U H L S
  let E:=genericOut U H L S
  have hi:=energy_below (envelope_invariant_below hW b c s t) (invariantOut_positive U H L S) F
  have he:=energy_below (envelope_reflected_below hW b c s t) (genericOut_positive U H L S) F
  have hO : N0Out (D) L S=I+E := by dsimp only [I,E,genericOut];abel
  rw [hO,jointEnergy_add_right,placed_full_average hW b c s t I (invariantOut_moves U H L S) F,
    placed_half_average hW b c s t E (genericOut_reflected U H L S) F]
  exact add_le_add hi (he.trans_eq (energy_smul _ _ _ _))

/-- The scalar difference on the right is exactly the envelope's energy
on Ñ minus its energy on Ñ₀. The native signed λ, the CP3 bracket, its
two distinct backgrounds and the independent-halves reserve all occur
in their original positions. -/
theorem signed_exterior_residual (L : ℕ) (S : Finset (ScaleAtom L)) (b c : Blk) (s t : Bool) {α β : ℝ}
    (ha : 0≤α) (hd : 0≤β) (Z : SlotMeasure (Label b)) (W : SlotMeasure (Label c))
    (hb : Arm hW b s α Z) (hc : Arm hW c t β W)
    (F : (∀k,pairFam (Label b×Label c) (OutsideLabel L S) k)→ℝ) :
    let P:=placedEnvelope hW b c s t (weight s t)
    |jointEnergy (binary Z W) (lamOut (D) L S) F| ≤
      (α*β)*(jointEnergy (varianceLaw hW b c s t) (invariantOut U H L S) F+
        (κHQ (classIndex s t):ℝ)*jointEnergy (pairDiagonal hW b c s t) (genericOut U H L S) F+
        (jointEnergy P (NOut (D) L S) F-jointEnergy P (N0Out (D) L S) F))+
      remPolynomial b c α β*jointEnergy (pairDiagonal hW b c s t) (NOut (D) L S) F := by
  intro P
  have h₀:=positive_envelope U H L S b c s t F
  have hraw:=raw_envelope hW b c s t ha hd Z W hb hc (NOut (D) L S) (lamOut (D) L S) (bracketOut (D) L S) F
  refine hraw.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (mul_nonneg ha hd)) le_rfl)
  change jointEnergy P (NOut (D) L S) F≤_+(jointEnergy P (NOut (D) L S) F-jointEnergy P (N0Out (D) L S) F)
  change jointEnergy P (N0Out (D) L S) F≤_ at h₀
  linarith only [h₀]

end Sarkozy.RecordInduction.Selected.Repair.MatchingStar
