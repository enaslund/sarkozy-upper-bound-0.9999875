module

public import Supplement.PhysicalSelectedJointReduction
public import Supplement.PhysicalProductionUpperFamily

/-! Expand only the finite upper blocks in the actual CP4 comparison and the two
CP6 means. At a changed upper coordinate the two diagonal records coincide as
measures, including their raw weights. At every exterior coordinate the full
comparison and its two matching envelopes stay inside a single CP6 bracket. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.FiniteUpper

open Finset Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor Sarkozy.MainAnchor
  Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.TheoremC Sarkozy.BlockSpecPaper
  Sarkozy.RecordInduction.BlockClosing Sarkozy.PaperFrame Sarkozy.FourierArithmetic
  Sarkozy.Functional Sarkozy.Comparison Sarkozy.RecordExpansion Sarkozy.RecordInduction.Production
  Sarkozy.EnvelopeInputs Sarkozy.EnvelopeEnergiesPaper

set_option synthInstance.maxSize 1024
set_option maxRecDepth 8192

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  {I : PrefixFamily hW hMR hFour A} {G : Refinement I.toFamily} {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (prefixOnly G) d)

local notation "D" => productionData H
local notation "blocks" => paperAtomMap blockMap
local notation "Fₗ" => blockLift paperM0 blocks paperTail
local notation "AtomLaw" => TheoremCBlock.AtomMeasure paperM0 blocks paperTail

/-- The image contains each finite upper block exactly once. -/
noncomputable def sites (L : ℕ) : Finset (ScaleAtom L) := univ.map (upperAtom L)

inductive Channel | comparison | left | right

/-- The actual three coordinates of the CP6 bracket. -/
noncomputable def full (c : Channel) (L : ℕ) (b : ScaleAtom L) : AtomLaw L b :=
  match c with
  | .comparison => (productionData H).CL.ν L b
  | .left => (productionData H).ME.ML L b
  | .right => (productionData H).ME.MR L b

/-- The empty upper word. The exterior still carries the entire CP6 bracket. -/
noncomputable def base (c : Channel) (L : ℕ) (b : ScaleAtom L) : AtomLaw L b :=
  if b ∈ sites L then
    match c with
    | .comparison => (productionData H).FS.lam L b
    | .left | .right => (productionData H).GB.N L b
  else full H c L b

/-- Split both upper diagonals by the very same CP4 record and its change type. -/
noncomputable def letter (c : Channel) (L : ℕ) (b : ScaleAtom L) (t : (productionData H).CL.T L b)
    (e : ChangeType) : AtomLaw L b :=
  if b ∈ sites L then
    match c with
    | .comparison => (productionData H).CL.ζ L b t e
    | .left | .right => (productionData H).CL.πt L b t e • (productionData H).CL.D L b t e
  else 0

attribute [local irreducible] sites

private theorem base_bracket (L : ℕ) (b : ScaleAtom L) :
    reservedCut.Bracket (base H .left L b) (base H .comparison L b) (base H .right L b) := by
  by_cases hb : b ∈ sites L
  · simp only [base,ite_eq_left hb]
    exact (productionData H).GB.bracket L b
  · simp only [base,ite_eq_right hb,full]
    exact (productionData H).ME.bracket L b

private theorem letter_bracket (L : ℕ) (b : ScaleAtom L) (t : (productionData H).CL.T L b) (e : ChangeType) :
    reservedCut.Bracket (letter H .left L b t e) (letter H .comparison L b t e) (letter H .right L b t e) := by
  by_cases hb : b ∈ sites L
  · simp only [letter,ite_eq_left hb]
    exact (productionData H).CL.bracket L b t e
  · simp only [letter,ite_eq_right hb]
    exact bracket_zero _

private theorem is_upper {L : ℕ} {b : ScaleAtom L} (hb : b ∈ sites L) :
    ∃ u, upperAtom L u = b := by
  obtain ⟨u,_,hu⟩ := mem_map.mp (show b ∈ univ.map (upperAtom L) by simpa only [sites] using hb)
  exact ⟨u,hu⟩

private theorem expand_at (c : Channel) (L : ℕ) (b : ScaleAtom L) :
    full H c L b = base H c L b + ∑ t, (letter H c L b t .sym + letter H c L b t .skew) := by
  by_cases hb : b ∈ sites L
  · obtain ⟨u,rfl⟩ := is_upper hb
    simp only [base,letter,ite_eq_left hb]
    cases c with
    | comparison => exact (productionData H).nu_eq L _
    | left =>
      change (productionData H).GB.N L _ + TheoremCBlock.Structured.envIncL D L _ = (productionData H).GB.N L _ + TheoremCBlock.Structured.wrapInc D L _
      rw [(matching_upper_eq H L u).1]
    | right =>
      change (productionData H).GB.N L _ + TheoremCBlock.Structured.envIncR D L _ = (productionData H).GB.N L _ + TheoremCBlock.Structured.wrapInc D L _
      rw [(matching_upper_eq H L u).2]
  · simp only [base,letter,ite_eq_right hb,add_zero,sum_const_zero]

/-- A word can contain either change type for any actual record, once per site. -/
noncomputable def words (L : ℕ) : Finset (Choice ((productionData H).CL.T L)) := open Classical in
  (univ.erase Choice.empty).filter fun ω => ω.support ⊆ sites L

private theorem invalid_word {L : ℕ} {ω : Choice ((productionData H).CL.T L)} (bad : ¬ω.support ⊆ sites L) (c : Channel) :
    choiceLaw (base H c L) (letter H c L) ω = 0 := by
  classical
  obtain ⟨b,hb,hx⟩ := not_subset.mp bad
  apply Sarkozy.BracketEnergy.tensorLaw_eq_zero_of_factor _ b
  have hs := (mem_filter.mp hb).2
  cases hω : ω b with
  | none => simp [hω] at hs
  | some p => simp [entryFactor,letter,hx]

/-- Exact measure identity on the genuine finite upper choices. Both positive
diagonals and the signed comparison use the same set of words. -/
theorem expand (c : Channel) (L : ℕ) :
    tensorLaw (full H c L) - tensorLaw (base H c L) =
      ∑ ω ∈ words H L, choiceLaw (base H c L) (letter H c L) ω := by
  classical
  rw [tensorLaw_sub_eq_sum (expand_at H c L),Finset.filter_ne',words,sum_filter]
  apply sum_congr rfl
  intro ω _
  by_cases h : ω.support ⊆ sites L
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]
    exact invalid_word H h c

/-- A single finite upper word with all other coordinates in their physical
laws, before any absolute value or averaging of the two sides. -/
theorem word_bracket (L : ℕ) (ω : Choice ((productionData H).CL.T L)) :
    reservedCut.Bracket (choiceLaw (base H .left L) (letter H .left L) ω)
      (choiceLaw (base H .comparison L) (letter H .comparison L) ω)
      (choiceLaw (base H .right L) (letter H .right L) ω) := by
  apply ReflectionCut.Bracket.tensor
  intro b
  cases h : ω b with
  | none => exact base_bracket H L b
  | some k => exact letter_bracket H L b k.1 k.2

/-- Any class of record, orientation and parity choices shares a bracket. -/
theorem class_bracket (L : ℕ) (s : Finset (Choice ((productionData H).CL.T L))) :
    reservedCut.Bracket (∑ ω ∈ s,choiceLaw (base H .left L) (letter H .left L) ω)
      (∑ ω ∈ s,choiceLaw (base H .comparison L) (letter H .comparison L) ω)
      (∑ ω ∈ s,choiceLaw (base H .right L) (letter H .right L) ω) :=
  bracket_sum s fun ω _ => word_bracket H L ω

/-- The finite-upper difference of the three full tensors itself forms a
bracket. Distinct mixed terms appear once, regardless of their upper degree. -/
theorem difference_bracket (L : ℕ) :
    reservedCut.Bracket (tensorLaw (full H .left L) - tensorLaw (base H .left L))
      (tensorLaw (full H .comparison L) - tensorLaw (base H .comparison L))
      (tensorLaw (full H .right L) - tensorLaw (base H .right L)) := by
  rw [expand H .left L,expand H .comparison L,expand H .right L]
  exact class_bracket H L _

end Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
