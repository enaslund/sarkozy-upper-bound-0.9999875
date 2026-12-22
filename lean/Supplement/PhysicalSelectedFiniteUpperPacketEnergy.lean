module

public import Supplement.PhysicalSelectedFiniteUpperOrientations

/-! Induction bound for an entire physical upper orientation and each
compatible middle diagram. Its scale and variation contain only the
selected blocks, with each actual packet mass included once. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.FiniteUpper

open Filter Finset Sarkozy.Allocation Sarkozy.ClassData Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.TheoremC
  Sarkozy.BlockSpecPaper Sarkozy.UpperComparison Sarkozy.FirstStagePaper Sarkozy.MainAnchor Sarkozy.BlockAnchor
  Sarkozy.CancellationSteps Sarkozy.MainTarget Sarkozy.RecordExpansion Sarkozy.RecordExpansion.Choice Sarkozy.BlockFrame
  Sarkozy.PartVRecords Sarkozy.Functional Sarkozy.TheoremCBlock Sarkozy.BracketEnergy Sarkozy.MiddleRefinement
  Sarkozy.DensityChain2 Sarkozy.DensityChain Sarkozy.IndexSupport Sarkozy.FourierArithmetic Sarkozy.EnvelopeInputs
  Sarkozy.RecordInduction.BlockClosing Sarkozy.RecordInduction.Production Sarkozy.EnvelopeEnergiesPaper
  Sarkozy.DensityFibre Sarkozy.Structured ChosenMiddle

set_option maxRecDepth 8192
set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 1024

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A) (g : FoldGrams hW A) {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (prefixOnly (refinementOfMiddle (U.toPrefix (hMR := hMR) (hFour := hFour) prices)
    (signedMiddleRefinements (hMR := hMR) (hFour := hFour) U (sideInputs hW A g)))) d)

local notation "D" => productionData H
local notation "blocks" => paperAtomMap blockMap
local notation "mods" => crtModuli paperM0 blocks paperTail
local notation "M₀" => modulus paperPr paperH
local notation "Qc" => cliqueConstant paperM0 paperEP

noncomputable def jointSites {L : ℕ} (κ : ScaleAtom L → Option ChangeType) (f : ScaleAtom L → Bool) :=
  markedSites κ ∪ activeMask f

noncomputable def packetSiteMass (L : ℕ) (κ : ScaleAtom L → Option ChangeType)
    (σ : ScaleAtom L → MeanSupport.Coarse) (a : ScaleAtom L) :=
  match κ a with
  | some e => packetMass H L a e
  | none => meanOrientationMass hW σ a

/-- At any first failure the same induction constant works simultaneously
for all nonempty upper orientations and all their middle backgrounds. -/
theorem packet_energy_upper :
    ∃ c : ℝ,0≤c ∧ Param.AtCounterexamples params (D).Y (fun L B =>
      ∀ (left : Bool) (κ : ScaleAtom L → Option ChangeType) (f : ScaleAtom L → Bool)
        (σ : ScaleAtom L → MeanSupport.Coarse) (j : ScaleAtom L → Fin 2),
      (markedSites κ).Nonempty → markedSites κ ⊆ sites L → MiddleSupport (activeMask f) →
      MeanSupport.Fits f σ → MeanOrientationFits σ j →
      |packetEnergy U g H left L B κ σ j| ≤
        (∏ a∈jointSites κ f,packetSiteMass U g H L κ σ a)*
          ((1+scaleU blockScale M₀ Qc stageTau L)*((stepR (mods L) (jointSites κ f) 1:ℕ):ℝ)^decay*(D).Y L B+
            c*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B)) := by
  classical
  obtain ⟨c,hc,ht⟩ := physical_plain_small H
  refine ⟨c,hc,?_⟩
  filter_upwards [ht,physicalPrefix_small U H] with L hL hmax
  intro C hC hi B hB hY left κ f σ j hn hu hm fit hj
  let E := jointSites κ f
  let K := packetRecord U g H left L κ σ j
  have support (a : ScaleAtom L) (h : a∈E) : a∈markedSites κ ∨ a∈activeMask f := mem_union.mp h
  have atSite (a : ScaleAtom L) (ha : a∈E) : IsPositiveRecord (K a) ∧
      (∀ hv : 0 < totalVariation (lawDensity (K a)),MixedLpBound (variationLaw _ hv) (72/params.densityExponent) 1) ∧
      mass (K a)=packetSiteMass U g H L κ σ a := by
    cases he : κ a with
    | none =>
      have hmid := (support a ha).resolve_left (by simp [markedSites,he])
      have hc' : σ a≠.inactive := fun h => Bool.noConfusion (((fit a).mp h).symm.trans (mem_filter.mp hmid).2)
      obtain ⟨b,i,rfl,hs⟩ := hm a hmid
      simpa only [K,packetRecord,packetSiteMass,he,meanOrientationMass] using
        mean_native_site U g H left L b i hs _ hc' _ (fun hg => hj _ (Or.inr hg))
    | some e =>
      have up : a∈sites L := hu (by simp [markedSites,he])
      obtain ⟨b,_,rfl⟩ := mem_map.mp (show a ∈ univ.map (upperAtom L) from up)
      simpa only [K,packetRecord,packetSiteMass,he] using diagonalPacket_facts H L b e
  have off (a : ScaleAtom L) (ha : a∉E) : K a=(D).R.law paperTail L a := by
    have hκ : κ a=none := by
      cases h : κ a with
      | none => rfl
      | some e => exact False.elim (ha (mem_union_left _ (show a∈markedSites κ by simp [markedSites,h])))
    have hf : f a=false := by
      cases h : f a with
      | false => rfl
      | true => exact False.elim (ha (mem_union_right _ (show a∈activeMask f from mem_filter.mpr ⟨mem_univ _,h⟩)))
    have hs := (fit a).mpr hf
    simp only [K,packetRecord,hκ,hs,hj a (Or.inl hs),meanOrientedRecord,ite_true]
  have hpre (t : PaperJt L) : Sum.inr t∉E := by
    intro h
    rcases support _ h with x|x
    · obtain ⟨_,_,hx⟩ := mem_map.mp (show Sum.inr t∈univ.map (upperAtom L) from hu x)
      cases hx
    · obtain ⟨_,_,hx,_⟩ := hm _ x
      cases hx
  have Epos : E.Nonempty := hn.mono (subset_union_left)
  have hp := hL C hC hi B hB hY E K Epos (fun a h => (atSite a h).1) (fun a h => (atSite a h).2.1) off (hmax E hpre)
  have mass_eq : selectionVariation L E K=∏ a∈E,packetSiteMass U g H L κ σ a := by
    rw [selectionVariation,←prod_coe_sort E (packetSiteMass U g H L κ σ)]
    apply prod_congr rfl
    intro a _
    exact (sum_abs_lawDensity_eq_mass _ (atSite a.val a.property).1.1).trans (atSite a.val a.property).2.2
  rw [mass_eq] at hp
  exact hp

end Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
