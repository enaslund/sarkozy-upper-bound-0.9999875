module

public import Supplement.PhysicalSelectedFiniteUpperPacketPrices

/-! Separate the upper assigned prices from the exact middle conductor factors
in the induction bound for nonempty upper orientations. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.FiniteUpper

open Filter Finset Sarkozy.Allocation Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.TheoremC Sarkozy.BlockSpecPaper
  Sarkozy.FirstStagePaper Sarkozy.MainAnchor Sarkozy.BlockAnchor Sarkozy.CancellationSteps Sarkozy.MainTarget
  Sarkozy.RecordExpansion Sarkozy.RecordExpansion.Choice Sarkozy.BlockFrame Sarkozy.PartVRecords Sarkozy.Functional
  Sarkozy.TheoremCBlock Sarkozy.BracketEnergy Sarkozy.MiddleRefinement Sarkozy.DensityChain2 Sarkozy.DensityChain
  Sarkozy.IndexSupport Sarkozy.FourierArithmetic Sarkozy.EnvelopeInputs Sarkozy.RecordInduction.BlockClosing
  Sarkozy.RecordInduction.Production Sarkozy.EnvelopeEnergiesPaper Sarkozy.DensityFibre Sarkozy.Structured ChosenMiddle

set_option maxRecDepth 16384
set_option linter.constructorNameAsVariable false
set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 1024

open Classical

theorem orientationPrice_mono {J : Type} [Fintype J] [DecidableEq J] {T : J → Type} [∀ a,Fintype (T a)]
    (π π' : ∀ a,T a → ChangeType → ℝ) (κ : J → Option ChangeType)
    (hz : ∀ a t e,0≤π a t e) (h : ∀ a t e,π a t e≤π' a t e) :
    orientationPrice π κ ≤ orientationPrice π' κ := by
  rw [orientationPrice_eq,orientationPrice_eq]
  apply sum_le_sum
  intro ω _
  exact prod_le_prod₀ (fun a _ => entryPrice_nonneg (hz a) (ω a)) (fun a _ => by
    cases ha : ω a with
    | none => rfl
    | some v => exact h a v.1 v.2)

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A) (g : FoldGrams hW A) {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (prefixOnly (refinementOfMiddle (U.toPrefix (hMR := hMR) (hFour := hFour) prices)
    (signedMiddleRefinements (hMR := hMR) (hFour := hFour) U (sideInputs hW A g)))) d)

local notation "D" => productionData H
local notation "blocks" => paperAtomMap blockMap
local notation "mods" => crtModuli paperM0 blocks paperTail

private theorem disjoint_sites {L : ℕ} {κ : ScaleAtom L → Option ChangeType} {f : ScaleAtom L → Bool}
    (hu : markedSites κ ⊆ sites L) (hm : ∀ a,f a=true → a∈middleSites L) :
    Disjoint (markedSites κ) (activeMask f) :=
  disjoint_left.mpr fun a ha hf => (mem_sdiff.mp (hm a (mem_filter.mp hf).2)).2 (hu ha)

/-- Any site weight splits multiplicatively into the full upper orientation
price and the oriented middle mass, since the two supports are disjoint. -/
theorem packet_mass_factors (L : ℕ) (κ : ScaleAtom L → Option ChangeType) (f : ScaleAtom L → Bool)
    (σ : ScaleAtom L → MeanSupport.Coarse) (q : ScaleAtom L → ℝ)
    (hu : markedSites κ ⊆ sites L) (hm : ∀ a,f a=true → a∈middleSites L) :
    (∏ a∈jointSites κ f,packetSiteMass U g H L κ σ a)*(∏ a∈jointSites κ f,q a)=
      orientationPrice (fun a t e => (D).CL.πt L a t e*q a) κ*
        ∏ a∈activeMask f,meanOrientationMass hW σ a*q a := by
  let π := fun a t e => (D).CL.πt L a t e*q a
  let u := fun a => groupSlot (entryPrice (π a)) (κ a)
  have dis := disjoint_sites hu hm
  rw [←prod_mul_distrib,jointSites,prod_union dis]
  apply congrArg₂ (·*·)
  · calc
      _ = ∏ a∈markedSites κ,u a := by
        apply prod_congr rfl
        intro a ha
        cases he : κ a with
        | none => simp [markedSites,he] at ha
        | some e =>
          simp only [u,π,packetSiteMass,he,groupSlot,entryPrice,packetMass,sum_mul]
      _ = ∏ a,u a := prod_subset (subset_univ _) fun a _ ha => by
        cases he : κ a with
        | none => simp only [u,he,groupSlot,entryPrice]
        | some e => exact False.elim (ha (by simp [markedSites,he]))
      _ = _ := rfl
  · apply prod_congr rfl
    intro a ha
    have off := disjoint_right.mp dis ha
    cases h : κ a with
    | none => simp only [packetSiteMass,h]
    | some e => exact False.elim (off (by simp [markedSites,h]))

private theorem middle_mass_nonneg (w : Target.Weil) {L : ℕ} (σ : ScaleAtom L → MeanSupport.Coarse)
    (a : ScaleAtom L) : 0 ≤ meanOrientationMass w σ a := by
  unfold meanOrientationMass
  split_ifs
  · rcases a with (q|b)|j
    · rfl
    · cases he : blockSite b with
      | inl i =>
        simp only [meanGenericMass,he]
        have h := physical_generic_mean_moment w b i
        exact (h.1.1 (fun _ => 1) (fun _ => zero_le_one)).trans_eq h.2.2
      | inr _ => simp only [meanGenericMass,he,le_rfl]
    · rfl
  · exact zero_le_one

/-- The exact square-step contribution to every mixed diagonal is covered
by the assigned monomial on its upper orientation and the physical middle price. -/
theorem packet_step_price (L : ℕ) (κ : ScaleAtom L → Option ChangeType) (f : ScaleAtom L → Bool)
    (σ : ScaleAtom L → MeanSupport.Coarse) (hu : markedSites κ ⊆ sites L)
    (hm : ∀ a,f a=true → a∈middleSites L) :
    (∏ a∈jointSites κ f,packetSiteMass U g H L κ σ a)*((stepR (mods L) (jointSites κ f) 1:ℕ):ℝ)^decay ≤
      orientationPrice ((D).CL.π L) κ * ∏ a∈activeMask f,scalarSiteFactor hW σ a := by
  let q (a : ScaleAtom L) := ((leastSquare (mods L a):ℕ):ℝ)^decay
  rw [stepR_rpow_eq_prod_coprime _ (crtModuli_pairwise blocks (paper_pairwise L)),
    packet_mass_factors U g H L κ f σ q hu hm]
  have pos : ∀ a,0 ≤ scalarSiteFactor hW σ a := fun a => mul_nonneg (middle_mass_nonneg hW σ a) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have ha : 0≤decay := by norm_num [decay]
  have qle := hselF_of_parity (D) (prefix_pairwise (paper_pairwise L))
    (parity_blockPaperStandingAt _ decay ha recordIndex) (hsel_blockPaperStandingAt _ decay ha recordIndex) L
  exact mul_le_mul_of_nonneg_right (orientationPrice_mono _ _ κ
    (fun a t e => mul_nonneg ((D).CL.πt_nonneg L a t e) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    (fun a t e => mul_le_mul_of_nonneg_left (qle a) ((D).CL.πt_nonneg L a t e)))
    (prod_nonneg (fun a _ => pos a))

end Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
