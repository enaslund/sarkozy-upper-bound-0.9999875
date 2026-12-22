module

public import Supplement.PhysicalSelectedFiniteUpperMiddleExcess
public import Supplement.PhysicalProductionAllEnergies
import all Supplement.PhysicalProductionClique

/-! The unchanged clique and tail comparison packets also satisfy the
selected density moment separately for each polarity. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.FiniteUpper

open Finset Sarkozy.TheoremC Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor
  Sarkozy.MainAnchor Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.PartV Sarkozy.BlockSpecPaper
  Sarkozy.RecordInduction.BlockClosing Sarkozy.RecordInduction.Production Sarkozy.Structured Sarkozy.Comparison
  Sarkozy.RecordExpansion Sarkozy.RecordExpansion.Choice Sarkozy.Variance
  Sarkozy.FirstStagePaper Sarkozy.TheoremCBlock Sarkozy.PartVRecords Sarkozy.Labellings
  Sarkozy.SignedComponents Sarkozy.MiddleComparison Sarkozy.MiddleRefinement ChosenMiddle
  Sarkozy.EnvelopeEnergiesPaper Sarkozy.DensityMoments Sarkozy.DensityUpgrade Sarkozy.DensityChain
  Sarkozy.UpperComparison Sarkozy.EnvelopesPaper Sarkozy.ComparisonLawPaper Sarkozy.CliqueDeletion
  Sarkozy.RecordInduction.ClosedClique Sarkozy.RecordInduction.TailIdentification Sarkozy.TailPrices Sarkozy.PaperFrame
open Classical
set_option synthInstance.maxSize 1024
set_option maxRecDepth 16384
set_option exponentiation.threshold 1024
set_option maxHeartbeats 700000

private noncomputable def cliqueCoeff (q : PrefixCoord) (six : Bool) : ChangeType → ℝ
  | .sym => PaperClique.symWeight blockMap q six
  | .skew => PaperClique.skewWeight q six

private theorem clique_sum (q : PrefixCoord) (six : Bool) (e : ChangeType) :
    let a := PaperClique.chosen blockMap q six
    (∑t : a.T,a.πt t e • a.D t e)=cliqueCoeff q six e • (cliqueDeletion blockMap q).env := by
  let sumAt (A : AtomComparison (signedIntegral (prefixAtomLaw blockMap q).weight) (paperPrefixAccepted blockMap (.inl q)) paperQueries) :=
    ∑t : A.T,A.πt t e • A.D t e
  change sumAt (PaperClique.chosen blockMap q six)=_
  unfold PaperClique.chosen
  by_cases h : six=true ∧ 2^16≤q.1.1
  · rw [dite_eq_left h]
    cases e <;> change (∑_:Unit,prefixEta digitPairs • (cliqueDeletion blockMap q).env)=_
    all_goals rw [univ_unique,sum_singleton];simp only [cliqueCoeff,PaperClique.symWeight,PaperClique.skewWeight,ite_eq_left h]
  · rw [dite_eq_right h]
    cases e <;> dsimp only [sumAt,DeletionInputs.toAtom,DeletionInputs.piT,cliqueCoeff,PaperClique.symWeight,PaperClique.skewWeight,ite_eq_right h]
    all_goals rw [univ_unique,sum_singleton,ite_eq_right h]

private noncomputable def channelAtom {Y : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y]
    {lam : SlotMeasure Y} {acc : Y → Y → Prop} {E : Type} {qs : Queries E}
    (A : AtomComparison lam acc qs) (e : ChangeType) := ∑t : A.T,A.πt t e • A.D t e

private theorem channelAtom_transport {Y : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y]
    {lam lam' : SlotMeasure Y} {acc : Y → Y → Prop} {E : Type} {qs : Queries E}
    (A : AtomComparison lam acc qs) (h : lam=lam') (e : ChangeType) : channelAtom (A.congrLam h) e=channelAtom A e := rfl

attribute [local irreducible] PaperClique.chosen cliqueCoeff

private theorem clique_sum_congr (q : PrefixCoord) (six : Bool) (e : ChangeType)
    {lam : SlotMeasure (PartVLaws.AtomLabel paperM0 (paperAtomMap blockMap) (.inl q))}
    (h : signedIntegral (prefixAtomLaw blockMap q).weight=lam) :
    let a := (PaperClique.chosen blockMap q six).congrLam h
    (∑t : a.T,a.πt t e • a.D t e)=cliqueCoeff q six e • (cliqueDeletion blockMap q).env :=
  (channelAtom_transport (PaperClique.chosen blockMap q six) h e).trans (clique_sum q six e)

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  {I : PrefixFamily hW hMR hFour A} {G : Refinement I.toFamily} {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (prefixOnly G) d)
local notation "D" => productionData H
local notation "AtomLaw" => TheoremCBlock.AtomMeasure paperM0 (paperAtomMap blockMap) paperTail

private theorem prefix_packet (L : ℕ) (β : PaperAtom Blk) (e : ChangeType) :
    fullPacket H L (.inl β) e=∑t : (I.toFamily.pre β).T,(I.toFamily.pre β).πt t e • (I.toFamily.pre β).D t e := rfl

theorem fullPacket_isPositive (L : ℕ) (a : ScaleAtom L) (e : ChangeType) : IsPositiveRecord (fullPacket H L a e) :=
  isPositiveRecord_sum univ _ (fun t _ => isPositiveRecord_smul
    ⟨((D).CL.D_prob L a t e).1,(D).CL.D_unif L a t e⟩ ((D).CL.πt_nonneg L a t e))

theorem clique_packet_moment (L : ℕ) (q : PrefixCoord) (e : ChangeType) :
    RecordMoment (fullPacket H L (.inl (.inl q)) e) params.densityExponent := by
  let k := cliqueCoeff q I.sixQueries e
  let M := (cliqueDeletion blockMap q).env
  have eq : fullPacket H L (.inl (.inl q)) e=k • M :=
    (prefix_packet H L (.inl q) e).trans (clique_sum_congr q I.sixQueries e
      (paperLam_inl hW (spec A hW) (TailCorrCore.tailInputsCorr hW hMR hFour) firstInputs q).symm)
  have hdiag (f : Slot → PartVLaws.AtomLabel paperM0 (paperAtomMap blockMap) (.inl q) → ℝ) : |M (fun z => ∏v, f v (z v))| ≤ ∏v,(FiniteLaw.uniform _).lpNorm (72/params.densityExponent) (f v) := by
    by_cases h : 2^16 ≤ q.1.1
    · exact physical_diagonal blockMap q h f
    · exact small_clique_unit_diagonal q (lt_of_not_ge h) f
  have prob : IsProbability M := (envelope_of_law reservedCut (cliqueDeletion blockMap q).κ (cliqueDeletion blockMap q).κ_unif).1
  have kpos : 0 ≤ k := by
    obtain ⟨a,b⟩ := PaperClique.weights_nonneg blockMap q I.sixQueries
    cases e with
    | sym => simpa only [k,cliqueCoeff] using a
    | skew => simpa only [k,cliqueCoeff] using b
  refine recordMoment_of_variation _ (fullPacket_isPositive H L (.inl (.inl q)) e).1 _ ?_
  rw [eq]
  exact variation_of_positive_multiple M prob kpos hdiag

theorem tail_packet_recordMoment (L : ℕ) (j : PaperJt L) (e : ChangeType) :
    RecordMoment (fullPacket H L (.inr j) e) params.densityExponent := by
  let P := paperTail L j
  let h4 := P4_le_paperTail j
  let c := fun i => atomRecordPrice hW h4 i e
  let μ := diagonalLaw (tailNe hW h4)
  have pos (i) : 0 ≤ c i := recordPrice_nonneg hW h4 i e
  have eq : fullPacket H L (.inr j) e=tildeMeasure c μ := by
    change (∑i,c i • tailEnv P (tailNe hW h4) i)=_
    unfold tildeMeasure
    exact sum_congr rfl (fun i _ => congrArg (c i • ·) (tailEnv_eq_diagonalLaw (tailNe hW h4) i))
  refine recordMoment_of_variation _ (fullPacket_isPositive H L (.inr j) e).1 _ ?_
  intro hv
  obtain ⟨ht,h⟩ := variation_eq_weightedCompletion _ c pos μ eq hv
  rw [h]
  exact (tail_packet_moment hW h4 e ht).mono_exponent zero_le_one (by norm_num) (by norm_num [params])

end Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
