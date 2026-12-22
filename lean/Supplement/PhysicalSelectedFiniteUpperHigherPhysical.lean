module

public import Supplement.PhysicalSelectedFiniteUpperHigherSupports
import all Supplement.PhysicalSelectedFiniteUpperPacketSum

/-! Bound the true higher matching price by its injective enumeration in
four physical site sets and a nonempty upper orientation. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.FiniteUpper

open Filter Finset Function Sarkozy.BlockFrame Sarkozy.MainAnchor Sarkozy.BlockAnchor Sarkozy.MainTarget
  Sarkozy.CancellationSteps Sarkozy.PartVLaws Sarkozy.PartV Sarkozy.TheoremC Sarkozy.BlockSpecPaper
  Sarkozy.RecordInduction.BlockClosing Sarkozy.Functional Sarkozy.Comparison Sarkozy.RecordExpansion
  Sarkozy.RecordInduction.Production Sarkozy.Variance Sarkozy.FirstStagePaper Sarkozy.MiddleRefinement
  Sarkozy.EnvelopeEnergiesPaper Sarkozy.EnvelopeInputs Sarkozy.TheoremCBlock
  Sarkozy.BracketEnergy Sarkozy.Structured Sarkozy.DensityChain2 Sarkozy.FourierArithmetic ChosenMiddle
open Sarkozy.MiddleComparison Sarkozy.DensityChain Sarkozy.PaperFrame Sarkozy.RecordExpansion.Choice Sarkozy.IndexSupport
open Classical

set_option synthInstance.maxSize 1024
set_option maxRecDepth 16384
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1000000

local notation "M₀" => modulus paperPr paperH
local notation "Qc" => cliqueConstant paperM0 paperEP

set_option linter.constructorNameAsVariable false

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A) (g : FoldGrams hW A)
  (H : ComplementBounds (prefixOnly (refinementOfMiddle (U.toPrefix (hMR := hMR) (hFour := hFour) prices)
    (signedMiddleRefinements (hMR := hMR) (hFour := hFour) U (sideInputs hW A g)))) LedgerInputs.publishedChannels)

local notation "D" => productionData H
local notation "blocks" => paperAtomMap blockMap
local notation "mods" => crtModuli paperM0 blocks paperTail

theorem site_charges_nonneg (w : Target.Weil) {L : ℕ} (a : ScaleAtom L) :
    0 ≤ armAt w a ∧ 0 ≤ invariantAt w a ∧ 0 ≤ genericAt w a := by
  have q : 0 ≤ squareSitePrice L a := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have h := meanResources_order w L a
  have gm := middle_mass_nonneg w (fun _ : ScaleAtom L => MeanSupport.Coarse.generic) a
  simp only [meanOrientationMass,ite_true] at gm
  exact ⟨mul_nonneg (mul_nonneg (by norm_num) h.1) q,mul_nonneg (mul_nonneg (by norm_num) (h.2.1.trans h.2.2)) q,
    mul_nonneg gm q⟩

private theorem orientation_nonneg (L : ℕ) (u : ScaleAtom L → Option ChangeType) :
    0 ≤ orientationPrice ((D).CL.π L) u := by
  rw [orientationPrice_eq]
  exact sum_nonneg fun ω _ => monomial_nonneg (fun a t e => mul_nonneg ((D).CL.πt_nonneg L a t e) ((D).selectionFactor_nonneg L a)) ω

attribute [local irreducible] higherWords higherSlots asSlots higherMarkPrice touchingEven creditedOrientations markedSites validRawShape matchingPart foldMask slotCost

/-- All raw words outside the credited subseries have at least two matching
marks. In the enlarged positive sum their two parities still agree. -/

theorem higherRawPrice_le_slots (L : ℕ) :
    higherRawPrice U g H L ≤ ∑t∈higherSlots (sites L) (middleSites L),
      slotCost (armAt hW) (invariantAt hW) (genericAt hW) (orientationPrice ((D).CL.π L)) t := by
  let Q := slotCost (armAt hW) (invariantAt hW) (genericAt hW) (orientationPrice ((D).CL.π L))
  let m := middleSites L
  let u := sites L
  let K := higherWords u m
  let pair := asSlots u
  have hQ (t) : 0 ≤ Q t := slotCost_nonneg _ _ _ _ (fun a => (site_charges_nonneg hW a).1)
    (fun a => (site_charges_nonneg hW a).2.1) (fun a => (site_charges_nonneg hW a).2.2) (orientation_nonneg U g H L) t
  have upper : higherRawPrice U g H L ≤ ∑z∈K,Q (pair z) := by
    unfold higherRawPrice
    rw [show (∑z∈K,Q (pair z)) = ∑σ : ScaleAtom L → MeanSupport.Coarse,∑κ : ScaleAtom L → Option ChangeType,
      (if (σ,κ)∈K then Q (pair (σ,κ)) else 0) by
      let ψ := fun z : HigherWord (ScaleAtom L) => if z∈K then Q (pair z) else 0
      change _ = ∑σ,∑κ,ψ (σ,κ)
      rw [←Fintype.sum_prod_type ψ]
      simp only [ψ,←sum_filter,filter_mem_eq_inter,univ_inter]]
    apply sum_le_sum
    intro σ _
    let W := touchingEven u \ creditedOrientations u m σ
    calc
      _ ≤ ∑κ∈W, (if (σ,κ)∈K then Q (pair (σ,κ)) else 0) := by
        apply sum_le_sum
        intro κ hκ
        have physical : κ∈touchingEven u := (mem_sdiff.mp hκ).1
        simp only [touchingEven,mem_filter,mem_univ,true_and] at physical
        by_cases yes : validRawShape u m κ σ ∧ 2 ≤ (matchingPart κ σ).card
        · have hWrd : (σ,κ)∈K := by simp only [K,higherWords,mem_filter,mem_univ,true_and];exact ⟨yes.1,yes.2,physical⟩
          rw [ite_eq_left hWrd]
          simp only [higherMarkPrice,u,m] at yes ⊢
          rw [ite_eq_left yes]
          change _ ≤ slotCost _ _ _ _ (asSlots u (σ,κ))
          unfold slotCost asSlots
          have mon := higher_monomial hW σ (matchingPart κ σ) (by unfold matchingPart;exact inter_subset_left)
          dsimp only
          linarith only [congrArg (·*orientationPrice ((D).CL.π L) (upperPart u κ)) mon]
        · have zero : higherMarkPrice U g H L κ σ=0 := by unfold higherMarkPrice;exact ite_eq_right yes
          exact zero.le.trans (ite_nonneg (hQ _) le_rfl)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun κ _ _ => ite_nonneg (hQ _) le_rfl
  have dis : Disjoint u m := disjoint_left.mpr fun a hu hm => (mem_sdiff.mp hm).2 hu
  obtain ⟨inj,fit⟩ := higher_encoding u m dis
  exact upper.trans (calc
    (∑z∈K,Q (pair z)) = ∑t∈K.image pair,Q t := (sum_image inj).symm
    _ ≤ ∑t∈higherSlots u m,Q t := sum_le_sum_of_subset_of_nonneg
      (show K.image pair ⊆ higherSlots u m from image_subset_iff.mpr fit) fun t _ _ => hQ t)

end Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
