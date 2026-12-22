module

public import Supplement.PhysicalSelectedFiniteUpperClosing

/-! Resolve each finite-upper comparison word into the original full CP4
selections. Only even total skew parity survives, so an odd upper word needs
an odd exterior contribution on the same physical test. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.FiniteUpper

open Finset Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor Sarkozy.MainAnchor
  Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.TheoremC Sarkozy.BlockSpecPaper
  Sarkozy.RecordInduction.BlockClosing Sarkozy.PaperFrame Sarkozy.FourierArithmetic
  Sarkozy.Functional Sarkozy.Comparison Sarkozy.RecordExpansion Sarkozy.RecordExpansion.Choice
  Sarkozy.RecordInduction.Production Sarkozy.EnvelopeInputs Sarkozy.EnvelopeEnergiesPaper

set_option synthInstance.maxSize 1024
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024
set_option linter.constructorNameAsVariable false

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  {I : PrefixFamily hW hMR hFour A} {G : Refinement I.toFamily} {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (prefixOnly G) d)

local notation "blocks" => paperAtomMap blockMap
local notation "Fₗ" => blockLift paperM0 blocks paperTail

/-- Restrict the original CP4 word, keeping the record index and change type. -/
noncomputable def restrictWord (L : ℕ) (σ : Choice ((productionData H).CL.T L)) : Choice ((productionData H).CL.T L) :=
  fun a => if a ∈ sites L then σ a else none

attribute [local irreducible] sites words

private theorem off_eq_none {L : ℕ} {ω : Choice ((productionData H).CL.T L)} (hw : ω.support ⊆ sites L)
    {a : ScaleAtom L} (ha : a ∉ sites L) : ω a = none := by
  cases h : ω a with
  | none => rfl
  | some p => exact False.elim (ha (hw (mem_filter.mpr ⟨mem_univ _,by simp [h]⟩)))

private theorem restrict_eq_iff {L : ℕ} {ω : Choice ((productionData H).CL.T L)} (hw : ω.support ⊆ sites L)
    (σ : Choice ((productionData H).CL.T L)) : restrictWord H L σ = ω ↔ ∀ a ∈ sites L, σ a = ω a := by
  constructor
  · intro h a ha
    simpa only [restrictWord,ite_eq_left ha] using congrFun h a
  · intro h
    funext a
    by_cases ha : a ∈ sites L
    · simpa only [restrictWord,ite_eq_left ha] using h a ha
    · simpa only [restrictWord,ite_eq_right ha] using (off_eq_none H hw ha).symm

/-- Measure equality before diagonal evaluation. It retains the original
signed changes on arbitrarily many exterior atoms. -/
theorem word_fibre (L : ℕ) (ω : Choice ((productionData H).CL.T L)) (hw : ω.support ⊆ sites L) :
    choiceLaw (base H .comparison L) (letter H .comparison L) ω =
      ∑ σ ∈ univ.filter (fun σ : Choice ((productionData H).CL.T L) => restrictWord H L σ = ω),choiceLaw ((productionData H).FS.lam L) ((productionData H).CL.ζ L) σ := by
  classical
  let K (a : ScaleAtom L) (o : Option ((productionData H).CL.T L a × ChangeType)) :=
    if a ∈ sites L → o = ω a then entryFactor ((productionData H).FS.lam L a) ((productionData H).CL.ζ L a) o else 0
  have atSite a : entryFactor (base H .comparison L a) (letter H .comparison L a) (ω a) = ∑ o,K a o := by
    by_cases ha : a ∈ sites L
    · simp only [K,ha,true_implies,sum_ite_eq',mem_univ,ite_true]
      cases h : ω a <;> simp [entryFactor,base,letter,ha]
    · rw [off_eq_none H hw ha]
      simp only [K,ha,false_implies,ite_true,sum_entryFactor]
      change base H .comparison L a = _
      rw [base,ite_eq_right ha]
      exact (productionData H).nu_eq L a
  unfold choiceLaw
  rw [funext atSite,tensorLaw_sum,sum_filter]
  apply sum_congr rfl
  intro σ _
  by_cases h : restrictWord H L σ = ω
  · rw [ite_eq_left h]
    exact congrArg tensorLaw (funext fun a => ite_eq_left ((restrict_eq_iff H hw σ).mp h a))
  · rw [ite_eq_right h]
    obtain ⟨a,ha,hd⟩ := not_forall₂.mp (fun he => h ((restrict_eq_iff H hw σ).mpr he))
    apply Sarkozy.BracketEnergy.tensorLaw_eq_zero_of_factor _ a
    exact ite_eq_right (fun he => hd (he ha))

/-- The finite-upper word is exactly the sum over the original even CP4
selections extending it, without taking an absolute value. -/
theorem word_even_selections (L : ℕ) (B : Finset ℤ) (ω : Choice ((productionData H).CL.T L)) (hw : ω ∈ words H L) :
    term (base H .comparison L) (letter H .comparison L) (Fₗ L B) ω =
      ∑ σ ∈ univ.filter (fun σ : Choice ((productionData H).CL.T L) => restrictWord H L σ = ω ∧ IsSelection σ),
        term ((productionData H).FS.lam L) ((productionData H).CL.ζ L) (Fₗ L B) σ := by
  classical
  simp only [words,mem_filter,mem_erase,mem_univ,and_true] at hw
  have hn : ω ≠ Choice.empty := hw.1
  have hz : restrictWord H L Choice.empty = Choice.empty := by
    funext a
    simp [restrictWord,Choice.empty]
  rw [term,word_fibre H L ω hw.2,diagonalIntegral_sum,sum_filter,sum_filter]
  apply sum_congr rfl
  intro σ _
  by_cases hs : restrictWord H L σ = ω
  · have hσ : σ ≠ Choice.empty := fun he => hn (hs.symm.trans (he ▸ hz))
    simp only [hs,true_and,ite_true,IsSelection]
    by_cases hp : Even (skewCount σ)
    · rw [ite_eq_left (And.intro hσ hp)]
      rfl
    · rw [ite_eq_right (fun hh => hp hh.2)]
      exact term_eq_zero_of_odd reservedCut ((productionData H).GB.lam_sym L)
        (fun a t => isSymmetricAt_symPart reservedCut ((productionData H).CL.Δ L a t))
        (fun a t => isSkewAt_skewPart reservedCut ((productionData H).CL.Δ L a t))
        (Fₗ L B) σ (Nat.not_even_iff_odd.mp hp)
  · simp only [hs,false_and,ite_false]

/-- Every original signed word belongs to a unique upper fibre. -/
private theorem mem_choice_support {J : Type} [Fintype J] {T : J → Type} (σ : Choice T) (a : J) :
    a ∈ σ.support ↔ (σ a).isSome = true := by
  rw [Choice.support,mem_filter]
  simp only [mem_univ,true_and]

theorem restrict_mem_iff (L : ℕ) (σ : Choice ((productionData H).CL.T L)) :
    restrictWord H L σ ∈ words H L ↔ (σ.support ∩ sites L).Nonempty := by
  classical
  have support : (restrictWord H L σ).support = σ.support ∩ sites L := by
    apply Finset.ext
    intro a
    rw [mem_inter,mem_choice_support,mem_choice_support]
    unfold restrictWord
    by_cases ha : a ∈ sites L <;> simp [ha]
  simp only [words,mem_filter,mem_erase,mem_univ,and_true,←support_nonempty_iff,support,inter_subset_right]

private theorem sum_restrictions {J Ω : Type} [Fintype Ω] [DecidableEq J] (W : Finset J)
    (r : Ω → J) (sel : Ω → Prop) [DecidablePred sel] (g : Ω → ℝ) :
    (∑ w ∈ W, ∑ σ ∈ univ.filter (fun σ => r σ = w ∧ sel σ),g σ) =
      ∑ σ ∈ univ.filter (fun σ => sel σ ∧ r σ ∈ W),g σ := by
  classical
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro σ _
  by_cases h : sel σ
  · simp only [h,and_true,true_and,sum_ite_eq]
  · simp only [h,and_false,false_and,ite_false,sum_const_zero]

/-- The whole nonempty finite-upper loss in the closing inequality consists
exactly of the full signed comparison words with even total parity whose
support meets the finite upper blocks. -/
theorem changedComparison_even (L : ℕ) (B : Finset ℤ) :
    changedEnergy H .comparison L B =
      ∑ σ ∈ univ.filter (fun σ : Choice ((productionData H).CL.T L) => IsSelection σ ∧ (σ.support ∩ sites L).Nonempty),
        term ((productionData H).FS.lam L) ((productionData H).CL.ζ L) (Fₗ L B) σ := by
  classical
  rw [changedEnergy_words]
  calc
    _ = ∑ ω ∈ words H L, ∑ σ ∈ univ.filter (fun σ : Choice ((productionData H).CL.T L) => restrictWord H L σ = ω ∧ IsSelection σ),
            term ((productionData H).FS.lam L) ((productionData H).CL.ζ L) (Fₗ L B) σ :=
      sum_congr rfl fun ω h => word_even_selections H L B ω h
    _ = _ := by
      rw [sum_restrictions]
      apply sum_congr _ (fun _ _ => rfl)
      apply filter_congr
      intro σ _
      rw [restrict_mem_iff H L σ]

end Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
