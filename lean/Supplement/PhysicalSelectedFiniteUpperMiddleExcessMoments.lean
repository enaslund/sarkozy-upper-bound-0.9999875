module

public import Supplement.PhysicalSelectedFiniteUpperMiddleExcessFraction
public import Supplement.PhysicalSelectedFiniteUpperRawMoments
import all Supplement.PhysicalProductionMiddle
import all Supplement.PhysicalProductionMiddleFrame

/-! The physical nonraw middle diagonals have a unit normalized mixed
moment at the selected exponent, separately for the two comparison signs. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.FiniteUpper.MiddleExcess

open Finset Sarkozy.TheoremC Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor
  Sarkozy.MainAnchor Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.PartV Sarkozy.BlockSpecPaper
  Sarkozy.RecordInduction.BlockClosing Sarkozy.RecordInduction.Production Sarkozy.Structured Sarkozy.Comparison
  Sarkozy.RecordExpansion Sarkozy.RecordExpansion.Choice Sarkozy.Variance
  Sarkozy.FirstStagePaper Sarkozy.TheoremCBlock Sarkozy.PartVRecords Sarkozy.Labellings Sarkozy.MiddleRecords
  Sarkozy.SignedComponents Sarkozy.MiddleComparison Sarkozy.MiddleRefinement ChosenMiddle
  Sarkozy.EnvelopeEnergiesPaper Sarkozy.DensityMoments Sarkozy.DensityUpgrade Sarkozy.DensityChain
open Classical
set_option synthInstance.maxSize 1024
set_option maxRecDepth 16384
set_option exponentiation.threshold 1024
set_option maxHeartbeats 550000

variable {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    {D : FrameData X} {acc : X → X → Prop} {E : Type} {Q : Queries E}

noncomputable def remainderMeasure (R : Replacements D acc Q) (e : ChangeType) : SlotMeasure X :=
  (∑t,R.piT t e • envT D t) -
    (if e=.skew then armMass D • ((∑j,envT D (.inl (.inl j)))+∑j,envT D (.inl (.inr (.inl j)))) else 0)

theorem remainderMeasure_eq (R : Replacements D acc Q) (e : ChangeType) :
    remainderMeasure R e=tildeMeasure (price R e) (fun t => middleDiagonal D.F (middleEnvelopeIndex false t)) := by
  unfold remainderMeasure
  rw [←sum_reserved (envT D) (armMass D) e,←sum_sub_distrib]
  unfold tildeMeasure
  apply sum_congr rfl
  intro t _
  rw [standard_diagonal]
  unfold price
  module

theorem physical_measure_facts {b : Blk} (i : Fin 33) (hs : blockSite b=.inl i)
    (hne : MiddleNonempty (primes b)) (ρ : FiniteLaw (ZMod 6 × Fin 2 → PartV.BlockLabel (primes b)))
    (C : FoldComponents (primes b) hne) :
    let r := 1/√(blockLeast b:ℝ)
    let κ := prices i
    let R := (ofFoldM (primes b) (classThree_blockPrimes b) hne ρ (pieceWeights i) (pieceInputs i)
      (by positivity : 0 ≤ r) (firstInputs.bmin b) C MainFinal2.tPaper MainFinal2.tPaper_nonneg
      MainFinal2.tPaper_le_one (firstInputs.bmin b) κ.sF κ.aF κ.ℓ κ.sE κ.aE).toReplacements
    ∀e : ChangeType, IsPositiveRecord (remainderMeasure R e) ∧ RecordMoment (remainderMeasure R e) params.densityExponent ∧
      mass (remainderMeasure R e)=∑t,price R e t := by
  intro r κ R e
  obtain ⟨pos,frac⟩ := physical_fraction i hs hne ρ C e
  let c := price R e
  let μ := fun t => middleDiagonal (middleBlockFieldLaws (primes b) hne ρ) (middleEnvelopeIndex false t)
  let K := remainderMeasure R e
  have eq : K=tildeMeasure c μ := remainderMeasure_eq R e
  have hu (t) : HasUniformMarginals (μ t) := middle_diagonal_uniform (primes b) hne ρ _ (middle_tag_cases false t).1
  have pp : IsPositiveRecord K := eq ▸ isPositiveRecord_sum univ _ (fun t _ => isPositiveRecord_smul
    (isPositiveRecord_signedIntegral (μ t) (hu t)) (pos t))
  have mass_id : mass K=∑t,c t := by rw [eq];exact tildeMeasure_mass c μ
  refine ⟨pp,recordMoment_of_variation K pp.1 _ ?_,mass_id⟩
  intro hv
  obtain ⟨ht,he⟩ := variation_eq_weightedCompletion K c pos μ eq hv
  rw [he]
  have hp : ∀ j, 64 ≤ primes b j := fun j =>
    ((by decide : 64 ≤ 2^24).trans (two_pow_24_le_blockLeast b)).trans (blockLeast_le b j)
  have hcard : 2 ≤ Fintype.card (PartV.BlockLabel (primes b)) := by
    change 2 ≤ Fintype.card (∀j,ZMod (primes b j))
    obtain ⟨j,_⟩ := blockLeast_mem b
    apply Fintype.one_lt_card_iff.mpr
    exact ⟨fun _=>0,fun _=>1,fun h => (zero_ne_one : (0:ZMod (primes b j)) ≠ 1) (congrFun h j)⟩
  apply middle_record_packet hcard (physical_middle_log b i hs) middleConstantTags c pos ht μ (fun t _=>hu t) _ frac
  intro t ht
  exact middle_diagonal_L66 (primes b) hne ρ hp _ (middle_tag_cases false t).1
    (fun q => ht ((middle_tag_cases false t).2.mpr q))

end Sarkozy.RecordInduction.Selected.Repair.FiniteUpper.MiddleExcess
