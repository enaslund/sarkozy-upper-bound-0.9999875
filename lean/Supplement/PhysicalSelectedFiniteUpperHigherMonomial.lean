module

public import Supplement.PhysicalSelectedFiniteUpperHigherEnergies
public import Supplement.PhysicalSelectedFiniteUpperMeanCompletion

/-! A raw higher marking has the arm price at both folded and marked
matching sites. Only the unmarked matching sites keep the invariant price. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
open Finset Function Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.MainTarget
  Sarkozy.RecordExpansion Sarkozy.RecordExpansion.Choice Sarkozy.TheoremCBlock
  Sarkozy.BracketEnergy Sarkozy.DensityChain2 Sarkozy.DensityChain Sarkozy.PaperFrame
  Sarkozy.IndexSupport Sarkozy.EnvelopeInputs Sarkozy.RecordInduction.BlockClosing
  Sarkozy.RecordInduction.Production Sarkozy.EnvelopeEnergiesPaper ChosenMiddle
open Classical

noncomputable def armAt (w : Target.Weil) {L : ℕ} (a : ScaleAtom L) :=
  2*(meanMatchingResources w L a).1*squareSitePrice L a

noncomputable def invariantAt (w : Target.Weil) {L : ℕ} (a : ScaleAtom L) :=
  2*(meanMatchingResources w L a).2*squareSitePrice L a

noncomputable def genericAt (w : Target.Weil) {L : ℕ} (a : ScaleAtom L) :=
  meanGenericMass w L a*squareSitePrice L a

theorem higher_monomial (w : Target.Weil) {L : ℕ} (σ : ScaleAtom L → MeanSupport.Coarse)
    (T : Finset (ScaleAtom L)) (sub : T ⊆ matchingMask σ) :
    (∏a,markedRate w σ T a)*(2:ℝ)^((foldMask σ).card+(matchingMask σ).card)*
      (∏a∈activeMask (shapeSupport σ),scalarSiteFactor w σ a) =
    (∏a∈foldMask σ,armAt w a)*(∏a∈T,armAt w a)*
      (∏a∈matchingMask σ \ T,invariantAt w a)*(∏a∈genericMask σ,genericAt w a) := by
  have fold : (2:ℝ)^(foldMask σ).card = ∏a,if a∈foldMask σ then (2:ℝ) else 1 := by rw [prod_ite_mem_eq,prod_const]
  have matching : (2:ℝ)^(matchingMask σ).card = ∏a,if a∈matchingMask σ then (2:ℝ) else 1 := by rw [prod_ite_mem_eq,prod_const]
  rw [pow_add,fold,matching,←prod_ite_mem_eq (activeMask _),←prod_ite_mem_eq (foldMask _),←prod_ite_mem_eq T,
    ←prod_ite_mem_eq (matchingMask _ \ T),←prod_ite_mem_eq (genericMask _)]
  simp only [←prod_mul_distrib]
  apply prod_congr rfl
  intro a _
  have hT : a∈T → σ a=.matching := fun h => (mem_filter.mp (sub h)).2
  by_cases ht : a∈T
  · have hs := hT ht
    simp [markedRate,armAt,foldMask,matchingMask,genericMask,ht,hs,
      activeMask,shapeSupport,scalarSiteFactor,meanOrientationMass,squareSitePrice,mul_comm]
  · cases hs : σ a <;>
      simp [markedRate,rawMeanSite,armAt,invariantAt,genericAt,foldMask,matchingMask,genericMask,ht,hs,
        activeMask,shapeSupport,scalarSiteFactor,meanOrientationMass,squareSitePrice,mul_comm]

end Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
