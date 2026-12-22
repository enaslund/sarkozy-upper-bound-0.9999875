module

public import Supplement.PhysicalSelectedFiniteUpperClosing

/-! The selected matching refinement supplies a bracket for the first-stage
law with just its replaced changes. Every remaining CP4 record occurs with
its original price on both CP6 sides. Expand exactly this class of records. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.Unreplaced

open Filter Finset Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor Sarkozy.MainAnchor
  Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.Structured Sarkozy.TheoremC Sarkozy.BlockSpecPaper
  Sarkozy.RecordInduction.BlockClosing Sarkozy.PaperFrame Sarkozy.FourierArithmetic
  Sarkozy.Functional Sarkozy.Comparison Sarkozy.RecordExpansion Sarkozy.RecordInduction.Production
  Sarkozy.EnvelopeInputs Sarkozy.EnvelopeEnergiesPaper Sarkozy.EnvelopesPaper
open scoped Topology

set_option synthInstance.maxSize 1024
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024
set_option linter.constructorNameAsVariable false

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  {I : PrefixFamily hW hMR hFour A} {G : Refinement I.toFamily} {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (prefixOnly G) d)

local notation "blocks" => paperAtomMap blockMap
local notation "Fₗ" => blockLift paperM0 blocks paperTail
local notation "AtomLaw" => TheoremCBlock.AtomMeasure paperM0 blocks paperTail
local notation "R" => onOthers (prefixOnly G)

open FiniteUpper (Channel full)

/-- Keep only the replaced CP4 records in the comparison and their actual
selected refinement on both mean sides. -/
noncomputable def core (c : Channel) (L : ℕ) (a : ScaleAtom L) : AtomLaw L a :=
  match c with
  | .comparison => (productionData H).FS.lam L a + ∑ t ∈ (R).repl L a,(productionData H).CL.Δ L a t
  | .left => (R).coreL L a
  | .right => (R).coreR L a

/-- Only records outside the replaced set carry an increment. Both means use
the identical weighted CP4 law for that specific symmetric or skew change. -/
noncomputable def letter (c : Channel) (L : ℕ) (a : ScaleAtom L) (t : I.toFamily.comparison.T L a)
    (e : ChangeType) : AtomLaw L a := open Classical in
  if t ∈ (R).repl L a then 0 else
    match c with
    | .comparison => (productionData H).CL.ζ L a t e
    | .left | .right => (productionData H).CL.πt L a t e • (productionData H).CL.D L a t e

private theorem split_changes {T M : Type} [Fintype T] [DecidableEq T] [AddCommGroup M]
    (s : Finset T) (p q : T → M) :
    (∑ t,(p t+q t)) = (∑ t ∈ s,(p t+q t)) +
      ∑ t,((if t ∈ s then 0 else p t)+(if t ∈ s then 0 else q t)) := by
  rw [show (∑ t ∈ s,(p t+q t)) = ∑ t,if t∈s then p t+q t else 0 by rw [sum_ite_mem,univ_inter], ←sum_add_distrib]
  exact sum_congr rfl fun t _ => by by_cases ht : t∈s <;> simp [ht]

private theorem site (c : Channel) (L : ℕ) (a : ScaleAtom L) :
    full H c L a = core H c L a + ∑ t,(letter H c L a t .sym + letter H c L a t .skew) := by
  classical
  let E := onOthers (prefixOnly G)
  have side (c : Channel) (h : c = .left ∨ c = .right) :
      E.extra L a = ∑ t,(letter H c L a t .sym + letter H c L a t .skew) := by
    unfold EnvelopeRefinement.extra
    apply sum_congr rfl
    intro t _
    rw [sum_changeType]
    by_cases ht : t ∈ (R).repl L a <;>
      rcases h with rfl|rfl <;> simp only [EnvelopeRefinement.normCoef,letter,E,ht,ite_true,ite_false,zero_smul] <;> rfl
  cases c with
  | comparison =>
    let CL := (productionData H).CL
    let T := I.toFamily.comparison.T L a
    let sym (t : T) := CL.ζ L a t .sym
    let skew (t : T) := CL.ζ L a t .skew
    let s : Finset T := E.repl L a
    have nu := (productionData H).nu_eq L a
    change full H .comparison L a = (productionData H).FS.lam L a + ∑ t : T,(sym t+skew t) at nu
    rw [nu,split_changes s sym skew,←add_assoc]
    have sumEq : (∑ t ∈ s, (sym t+skew t)) = ∑ t ∈ s, CL.Δ L a t :=
      sum_congr rfl fun t _ => symPart_add_skewPart reservedCut _
    rw [sumEq]
    rfl
  | left =>
    rw [←side .left (Or.inl rfl)]
    change _ + (∑ i,E.coefL L a i • E.recd L a i) = _ + E.extra L a
    rw [E.sum_coefL_smul]
    exact (add_assoc ..).symm
  | right =>
    rw [←side .right (Or.inr rfl)]
    change _ + (∑ i,E.coefR L a i • E.recd L a i) = _ + E.extra L a
    rw [E.sum_coefR_smul]
    exact (add_assoc ..).symm

/-- Every word of unreplaced records, with its full replaced exterior, is
bracketed by the two corresponding partial expansions of the matching means. -/
theorem word_bracket (L : ℕ) (ω : Choice (I.toFamily.comparison.T L)) :
    reservedCut.Bracket (choiceLaw (core H .left L) (letter H .left L) ω)
      (choiceLaw (core H .comparison L) (letter H .comparison L) ω)
      (choiceLaw (core H .right L) (letter H .right L) ω) := by
  classical
  apply ReflectionCut.Bracket.tensor
  intro a
  cases how : ω a with
  | none => exact (R).bracket L a
  | some k =>
    change reservedCut.Bracket (letter H .left L a k.1 k.2) (letter H .comparison L a k.1 k.2) (letter H .right L a k.1 k.2)
    by_cases h : k.1 ∈ (R).repl L a
    · simp only [letter,ite_eq_left h]
      exact bracket_zero _
    · simp only [letter,ite_eq_right h]
      exact (productionData H).CL.bracket L a k.1 k.2

/-- Simultaneous transfer for the entire nonempty part. The exterior inside
each CP4/CP6 tensor is the selected matching refinement itself. -/
theorem difference_bracket (L : ℕ) :
    reservedCut.Bracket (tensorLaw (full H .left L) - tensorLaw (core H .left L))
      (tensorLaw (full H .comparison L) - tensorLaw (core H .comparison L))
      (tensorLaw (full H .right L) - tensorLaw (core H .right L)) := by
  classical
  rw [tensorLaw_sub_eq_sum (site H .left L),tensorLaw_sub_eq_sum (site H .comparison L),tensorLaw_sub_eq_sum (site H .right L)]
  exact bracket_sum _ fun ω _ => word_bracket H L ω

/-- Signed discrepancy from replacing only the selected core records. -/
noncomputable def loss (L : ℕ) (B : Finset ℤ) :=
  diagonalIntegral (tensorLaw (core H .comparison L) - tensorLaw (full H .comparison L)) (Fₗ L B)

/-- The base comparison concerns just the selected replaced records. Every
remaining signed comparison word, including words on mixed supports, carries
coefficient 62 after the exact mean transfer. -/
noncomputable def residual (L : ℕ) (B : Finset ℤ) :=
  63*(energyFirst (productionData H).FS.lam Fₗ L B - diagonalIntegral (tensorLaw (core H .comparison L)) (Fₗ L B)) -
    (diagonalIntegral (tensorLaw (core H .left L)) (Fₗ L B) + diagonalIntegral (tensorLaw (core H .right L)) (Fₗ L B))/2 +
    62*loss H L B

theorem four_energies_le (L : ℕ) (B : Finset ℤ) :
    63 * (energyFirst (productionData H).FS.lam Fₗ L B - energyComparison (productionData H).CL.ν Fₗ L B) -
      (energyMean Fₗ (productionData H).ME.ML L B + energyMean Fₗ (productionData H).ME.MR L B)/2 ≤ residual H L B := by
  have q := (difference_bracket H L).nonneg (barHalf (Fₗ L B)) (barHalf (Fₗ L B))
  simp only [form_barHalf_eq_diagonal,diagonalIntegral_sub] at q
  unfold energyComparison energyMean
  rw [form_barHalf_eq_diagonal,form_barHalf_eq_diagonal,form_barHalf_eq_diagonal]
  change 63*(_ - diagonalIntegral (tensorLaw (full H .comparison L)) _) -
    (diagonalIntegral (tensorLaw (full H .left L)) _ + diagonalIntegral (tensorLaw (full H .right L)) _)/2 ≤ _
  unfold residual loss
  rw [diagonalIntegral_sub]
  linarith only [q]

theorem jointBound_of_residual (price : ℝ)
    (h : ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∃ c : ℝ, 0 ≤ c ∧
      Param.AtCounterexamples params (productionData H).Y fun L B =>
        residual H L B ≤ (64*price-1+ε L)*(productionData H).Y L B + remainder c L B) :
    JointBound (productionData H) price := by
  obtain ⟨ε,hε,c,hc,h⟩ := h
  refine ⟨ε,hε,c,hc,?_⟩
  filter_upwards [h] with L hl
  intro C hC hind B hB hY
  have hcard : Fintype.card Chamber = 6 := by decide
  rw [hcard]
  norm_num only [Nat.reducePow,Nat.cast_ofNat,Nat.reduceSub]
  exact (four_energies_le H L B).trans (hl C hC hind B hB hY)

end Sarkozy.RecordInduction.Selected.Repair.Unreplaced
