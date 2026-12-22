module

public import Supplement.PhysicalProductionReserved
public import Sarkozy.DensityFibre.HTermBound

/-! Uniform one-slot marginals of the absolute value of the original signed first-stage
differences, before folding. This is the marginal condition for the raw density comparison. -/

@[expose] public section

namespace Sarkozy.RecordInduction.Production

open Finset Function Sarkozy.Structured Sarkozy.PartV Sarkozy.PartVRecords Sarkozy.Labellings
  Sarkozy.Comparison Sarkozy.FirstStagePaper Sarkozy.TheoremC Sarkozy.BlockSpecPaper
  Sarkozy.BlockFrame Sarkozy.PartVLaws Sarkozy.CancellationSteps Sarkozy.EnvelopeEnergiesPaper

/-- Simultaneous translations act transitively on each slot even after taking the
absolute value of a signed weight. -/
theorem variation_marginals_of_translate {X : Type} [Fintype X] [DecidableEq X] [AddCommGroup X]
    (ρ : (Slot → X) → ℝ) (hρ : ∀ c z, ρ (fun v => z v + c) = ρ z) :
    selectedMarginalsUniform ρ := by
  classical
  intro v x
  let m (y : X) := ∑ z ∈ univ.filter (fun z : Slot → X => z v = y), |ρ z|
  have he (y : X) : m x = m y := by
    dsimp only [m]
    rw [sum_filter,sum_filter]
    let c := y - x
    let e : (Slot → X) ≃ (Slot → X) := Equiv.piCongrRight fun _ => Equiv.addRight c
    apply Fintype.sum_equiv e
    intro z
    have hiff : (e z) v = y ↔ z v = x := by
      change z v + (y-x) = y ↔ z v = x
      constructor <;> intro h <;> abel_nf at * <;> grind
    simp only [hiff,show ρ (e z) = ρ z from hρ c z]
  have hmass : (∑ y, m y) = totalVariation ρ := by
    exact sum_fiberwise univ (fun z : Slot → X => z v) (fun z => |ρ z|)
  have hcard : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  change m x = _
  apply (eq_div_iff hcard).mpr
  rw [← hmass,sum_congr rfl (fun y _ => (he y).symm),sum_const,card_univ,nsmul_eq_mul,mul_comm]

/-- Arbitrary alphabet reindexing preserves the absolute marginal identity, including
when the original signed functional has total mass zero. -/
theorem variation_marginals_pull {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (e : Y ≃ X) (K : SlotMeasure X) (h : selectedMarginalsUniform (lawDensity K)) :
    selectedMarginalsUniform (lawDensity (pullLaw e K)) := by
  intro v y
  have he : totalVariation (lawDensity (pullLaw e K)) = totalVariation (lawDensity K) :=
    sum_abs_lawDensity_pullLaw e K
  rw [he,Fintype.card_congr e,← h v (e y),sum_filter,sum_filter]
  apply Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl Slot) e)
  intro z
  change (if z v = y then |lawDensity (pullLaw e K) z| else 0) =
    if e (z v) = e y then |lawDensity K (fun w => e (z w))| else 0
  simp only [lawDensity_pullLaw,Equiv.apply_eq_iff_eq]

variable {ι : Type} [Fintype ι] [DecidableEq ι] (pr : ι → ℕ) [∀ i, Fact (pr i).Prime]
  (hne : MiddleNonempty pr) (h : ClassThreeBlock pr)

/-- The normalized replacement and the original matching share the same translation
symmetry on every prime of the block. Their signed difference retains it. -/
theorem middle_signed_marginals (s : Fin 2) (c : ℝ) :
    selectedMarginalsUniform (lawDensity (c • plusRec pr h s - c • matchRec pr hne s)) := by
  apply variation_marginals_of_translate
  intro β z
  let lamPlus := emit (blockPlusLaw pr h) (midDiagEmission (matching s))
  let lamOld := emit (blockGraphLaw pr (matchGraph (Fin 1)) hne.E1) (midDiagEmission (matching s))
  have hα (i : ι) : quadraticChar (ZMod (pr i)) (1 : ZMod (pr i)) = 1 := by simp
  have hp : lamPlus.weight (fun v => z v + β) = lamPlus.weight z := by
    apply weight_comp_of_expect_comp lamPlus (fun x => x+β) (add_left_injective β)
    intro F
    trans lamPlus.expect (fun w => F (fun v i => (1 : ZMod (pr i))*w v i + β i))
    · apply FiniteLaw.expect_congr
      intro w
      apply congrArg F
      funext v i
      simp only [one_mul,Pi.add_apply]
    · exact expect_emit_affine pr _ _ _ _ (blockPlusLaw_affine pr h _ β hα) F
  have hm : lamOld.weight (fun v => z v + β) = lamOld.weight z := by
    apply weight_comp_of_expect_comp lamOld (fun x => x+β) (add_left_injective β)
    intro F
    trans lamOld.expect (fun w => F (fun v i => (1 : ZMod (pr i))*w v i + β i))
    · apply FiniteLaw.expect_congr
      intro w
      apply congrArg F
      funext v i
      simp only [one_mul,Pi.add_apply]
    · exact expect_emit_affine pr _ _ _ _ (blockGraphLaw_expect_affine pr _ hne.E1 _ β hα) F
  change c * lawDensity (signedIntegral lamPlus.weight) _ - c * lawDensity (signedIntegral lamOld.weight) _ =
    c * lawDensity (signedIntegral lamPlus.weight) _ - c * lawDensity (signedIntegral lamOld.weight) _
  simp only [lawDensity_signedIntegral_eq]
  exact congrArg₂ (fun x y : ℝ => c*x-c*y) hp hm

private theorem spec_signed_marginals {B : Type} [Fintype B] [DecidableEq B]
    {blockOf : PaperJ0 → B} (w : Target.Weil) (In : FirstStageInputs blockOf) {b : B}
    (spec : PaperBlockSpec blockOf b) :
    ∀ i, selectedMarginalsUniform (lawDensity ((specStage w In spec).κ' i - (specStage w In spec).κ i)) := by
  cases spec with
  | upper _ => exact fun i => Empty.elim i
  | middleUniform M | middleIndividual M | middleCoherent M =>
    exact fun i => middle_signed_marginals _ M.hne (classThree_blockPrimes b) i _

end Sarkozy.RecordInduction.Production

namespace Sarkozy.RecordInduction.Selected.Repair

open Finset Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor Sarkozy.MainAnchor
  Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.Structured Sarkozy.TheoremC Sarkozy.BracketEnergy
  Sarkozy.BlockSpecPaper Sarkozy.RecordInduction.BlockClosing Sarkozy.PaperFrame Sarkozy.EnvelopeInputs
  Sarkozy.EnvelopeEnergiesPaper Sarkozy.DensityChain Sarkozy.DensityFibre Sarkozy.RecordInduction.Production

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  {I : PrefixFamily hW hMR hFour A} {G : Refinement I.toFamily} {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (prefixOnly G) d)

local notation "D" => productionData H
local notation "blocks" => paperAtomMap blockMap

/-- Each first-stage difference of the selected physical family has uniform variation
marginals on the block alphabet, with its original sign and magnitude. -/
theorem production_sharp_marginals (L : ℕ) (b : ScaleAtom L) :
    ∀ i, selectedMarginalsUniform (lawDensity ((productionData H).FS.κ' L b i - (productionData H).FS.κ L b i)) := by
  rcases b with (q | b) | j
  · exact fun i => Empty.elim i
  · exact spec_signed_marginals hW firstInputs _
  · exact fun i => Empty.elim i

/-- The absolute weight of every individual original piece has uniform slot marginals. -/
theorem production_sharp_piece_marginals (L : ℕ) (Q : ∀ b, TheoremCBlock.AtomMeasure paperM0 blocks paperTail L b)
    (hQ : ∀ b, IsPositiveRecord (Q b)) (b : ScaleAtom L) (x : HPiece D L b) :
    selectedMarginalsUniform (lawDensity (hpieceK D L Q b x)) := by
  rcases x with (_ | k) | (⟨i, _ | t⟩ | _)
  · exact selectedMarginalsUniform_lawDensity (isPositiveRecord_muLaw D L ((productionData H).S.p_prime L) b)
  · exact selectedMarginalsUniform_lawDensity ((productionData H).GB.κu_pos L b k)
  · exact production_sharp_marginals H L b i
  · cases t
    · exact selectedMarginalsUniform_lawDensity ((productionData H).FS.κ_pos L b i)
    · exact selectedMarginalsUniform_lawDensity ((productionData H).FS.κ'_pos L b i)
  · exact selectedMarginalsUniform_lawDensity (hQ b)

/-- Every selected sharp expansion term satisfies the marginal condition for the density
comparison on the full cyclic residue space, including the untouched coordinates. -/
theorem production_sharp_fibre_marginals (L : ℕ) (Q : ∀ b, TheoremCBlock.AtomMeasure paperM0 blocks paperTail L b)
    (hQ : ∀ b, IsPositiveRecord (Q b)) (φ : ∀ b, HPiece D L b) :
    selectedMarginalsUniform (selectedFibreWeight L (hTermAtoms D L φ) (fun b => hpieceK D L Q b (φ b))) := by
  apply selectedMarginalsUniform_liftWeight_uniform
  unfold selectedWeight
  apply selectedMarginalsUniform_prod
  intro b
  unfold crtLaws
  apply variation_marginals_pull
  change selectedMarginalsUniform (lawDensity (hpieceK D L Q b.val (φ b.val)))
  exact production_sharp_piece_marginals H L Q hQ b.1 (φ b.1)

end Sarkozy.RecordInduction.Selected.Repair
