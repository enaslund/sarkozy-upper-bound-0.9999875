module

public import Supplement.PhysicalSelectedJointNonrootCatalog

/-! The root-excluded physical middle reference is a single admissible packet at
the selected density exponent. Its two one-layer constant weights are retained. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle

open Finset Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.PartVRecords Sarkozy.Labellings Sarkozy.TheoremC
  Sarkozy.MiddleComparison Sarkozy.SignedComponents Sarkozy.RecordExpansion Sarkozy.BlockSpecPaper
  Sarkozy.FirstStagePaper Sarkozy.MiddleRecords Sarkozy.MainAnchor Sarkozy.OpsVariance
  Sarkozy.EnvelopeEnergiesPaper Sarkozy.RecordInduction.Production Sarkozy.DensityMoments Sarkozy.DensityUpgrade
  Sarkozy.MainTarget Sarkozy.Structured Sarkozy.EnvelopesPaper Sarkozy.CancellationSteps

abbrev NonrootTag := {j : MidIdx // j ∈ univ.erase OpsVariance.rootIdx}
def badTags : Finset NonrootTag := univ.filter fun j => nonrootBad j.val
def badOrientation (j : Fin 2) : NonrootTag := ⟨(false,⟨.C,j⟩),by simp [OpsVariance.rootIdx]⟩

private theorem badTags_eq : badTags = {badOrientation 0,badOrientation 1} := by decide +kernel

def nonrootRow (i : Fin 33) : NonrootRow := nonrootRows[i.val]'(nonrootRows_length.symm ▸ i.isLt)

set_option maxHeartbeats 0 in
private theorem rowPins : ∀ i : Fin 33,
    let a := nonrootRow i
    let w := CompletionData.record i
    a.X=pieceStart i ∧ a.a1=5*w.wD+w.vL ∧ a.a2=6*w.wR+5*w.vD ∧
      a.a3=2*w.wC+6*w.vR ∧ a.a4=2*w.vC := by decide +kernel

private theorem coefficient_sum (i : Fin 33) (r : ℝ) :
    let a := nonrootRow i
    (∑ j : NonrootTag,midCoeff (pieceWeights i) r j.val) =
      (a.a1:ℝ)*r + a.a2*r^2 + a.a3*r^3 + a.a4*r^4 := by
  intro a
  rw [Finset.sum_coe_sort,nonroot_mass,sum_midCoeff,midPoly,PType.sum_pType]
  obtain ⟨_,h₁,h₂,h₃,h₄⟩ := rowPins i
  dsimp only [a]
  rw [h₁,h₂,h₃,h₄]
  simp only [pieceWeights,CompletionRecord.weights,CompletionRecord.w,CompletionRecord.v,PType.mult,PType.deg]
  push_cast
  ring

private theorem bad_mass (i : Fin 33) (r : ℝ) :
    (∑ j ∈ badTags,midCoeff (pieceWeights i) r j.val) = ((nonrootRow i).a4:ℝ)*r^4 := by
  rw [badTags_eq,sum_pair (by decide),(rowPins i).2.2.2.2]
  change ((CompletionData.record i).vC:ℝ)*r^4 + ((CompletionData.record i).vC:ℝ)*r^4 = _
  push_cast
  ring

theorem physical_nonroot_fraction (b : Blk) (i : Fin 33) (hs : blockSite b = .inl i) :
    let r := 1/√(blockLeast b:ℝ)
    (∑ j ∈ badTags,midCoeff (pieceWeights i) r j.val)/(∑ j : NonrootTag,midCoeff (pieceWeights i) r j.val) ≤
      1661/200000000000000 := by
  intro r
  rw [bad_mass,coefficient_sum]
  have hx := siteStart_le_blockLeast b
  rw [hs] at hx
  have hmem : nonrootRow i ∈ nonrootRows := List.getElem_mem ..
  have h := nonrootRows_check _ hmem
  have hX : ((nonrootRow i).X:ℝ) ≤ blockLeast b := by rw [(rowPins i).1]; exact_mod_cast hx
  exact NonrootRow.sound h hX

theorem physical_nonroot_moment (b : Blk) (i : Fin 33) (hs : blockSite b = .inl i) (hn : MiddleNonempty (primes b))
    (ρ : FiniteLaw (ZMod 6 × Fin 2 → PartV.BlockLabel (primes b))) :
    let F := middleBlockFieldLaws (primes b) hn ρ
    let r := 1/√(blockLeast b:ℝ)
    let K := nonroot F (pieceWeights i) r
    ∀ hv : 0 < totalVariation (lawDensity K),MixedLpBound (variationLaw _ hv) (72/params.densityExponent) 1 := by
  intro F r K hv
  let c (j : NonrootTag) := midCoeff (pieceWeights i) r j.val
  let μ (j : NonrootTag) := midComponent F j.val
  have hr : 0 ≤ r := div_nonneg zero_le_one (Real.sqrt_nonneg _)
  have hc (j : NonrootTag) : 0 ≤ c j := midCoeff_nonneg (pieceWeights i) hr j.val
  have he : K = tildeMeasure c μ := by
    change (∑ j ∈ univ.erase OpsVariance.rootIdx,_ • signedIntegral (midComponent F j).weight) =
      ∑ j : NonrootTag,midCoeff (pieceWeights i) r j.val • signedIntegral (midComponent F j.val).weight
    exact (Finset.sum_coe_sort (univ.erase OpsVariance.rootIdx)
      (fun j : MidIdx => midCoeff (pieceWeights i) r j • signedIntegral (midComponent F j).weight)).symm
  obtain ⟨hpos,hμ⟩ := variation_eq_weightedCompletion K c hc μ he hv
  rw [hμ]
  have hcard : 2 ≤ Fintype.card (PartV.BlockLabel (primes b)) := by
    change 2 ≤ Fintype.card (∀ j, ZMod (primes b j))
    obtain ⟨j,_⟩ := blockLeast_mem b
    exact Fintype.one_lt_card_iff.mpr ⟨fun _ => 0,fun _ => 1,fun e =>
      (zero_ne_one : (0:ZMod (primes b j)) ≠ 1) (congrFun e j)⟩
  apply middle_record_packet hcard (physical_middle_log b i hs) badTags c hc hpos μ
  · intro j _
    exact nonroot_uniform (primes b) hn ρ j.val (mem_erase.mp j.property).1
  · intro j hj
    have h64 (k) : 64 ≤ primes b k := (show 64 ≤ Q3 by decide).trans (blockPrimes_mod_ge b k).2
    apply nonroot_good_moment _ h64 hn ρ j.val (mem_erase.mp j.property).1
    simpa only [badTags,mem_filter,mem_univ,true_and,Bool.not_eq_true] using hj
  · exact (physical_nonroot_fraction b i hs).trans (by norm_num)

theorem physical_nonroot_positive {b : Blk} (i : Fin 33) (hn : MiddleNonempty (primes b))
    (ρ : FiniteLaw (ZMod 6 × Fin 2 → PartV.BlockLabel (primes b))) {r : ℝ} (hr : 0 ≤ r) :
    IsPositiveRecord (nonroot (middleBlockFieldLaws (primes b) hn ρ) (pieceWeights i) r) := by
  apply DensityChain.isPositiveRecord_sum
  intro j hj
  exact DensityChain.isPositiveRecord_smul
    (DensityChain.isPositiveRecord_signedIntegral _ (nonroot_uniform (primes b) hn ρ j (mem_erase.mp hj).1))
    (midCoeff_nonneg _ hr j)

theorem nonroot_mass_eq {X : Type} [Fintype X] [DecidableEq X] (F : MiddleFieldLaws X) (W : MiddleWeights) (r : ℝ) :
    mass (nonroot F W r) = (∑ j,midCoeff W r j)-1 := by
  rw [←nonroot_mass]
  change (∑ j ∈ univ.erase OpsVariance.rootIdx,midCoeff W r j • signedIntegral (midComponent F j).weight) _ = _
  rw [LinearMap.sum_apply]
  refine sum_congr rfl fun j _ => ?_
  change midCoeff W r j*(midComponent F j).expect (fun _ => 1) = _
  rw [FiniteLaw.expect_const,mul_one]

end Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle
