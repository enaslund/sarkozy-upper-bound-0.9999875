module

public import Supplement.PhysicalProductionFibrePrice
public import Supplement.PhysicalProductionUpperFamily
public import Sarkozy.DensityChain.Paper

/-! Fibre prices of the actual matching or wrapping increments on any selection of upper blocks and tail primes. -/
@[expose] public section

namespace Sarkozy.RecordInduction.Selected.Repair

open Finset Function Sarkozy.TheoremC Sarkozy.TheoremCBlock Sarkozy.BlockFrame Sarkozy.BlockAnchor
  Sarkozy.MainAnchor Sarkozy.MainTarget Sarkozy.CancellationSteps Sarkozy.BlockSpecPaper
  Sarkozy.GramBracketPaper Sarkozy.FirstStagePaper Sarkozy.PartVLaws Sarkozy.BracketEnergy
  Sarkozy.EnvelopesPaper Sarkozy.Structured Sarkozy.RecordInduction.BlockClosing
  Sarkozy.RecordInduction.Production Sarkozy.EnvelopeEnergiesPaper Sarkozy.EnvelopeInputs
  Sarkozy.Functional Sarkozy.FourierArithmetic Sarkozy.IndexSupport Sarkozy.PaperFrame
open Sarkozy.TheoremCBlock.Structured (wrapInc envIncL envIncR)

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  {I : PrefixFamily hW hMR hFour A} {G : Refinement I.toFamily} {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (prefixOnly G) d)

/-- The comparison data of the selected physical family. -/
noncomputable abbrev productionData :=
  PhysicalRecords.toData (withAtomPrices (physical H (summability H)) (atomPrices H (summability H)))

local notation "D" => productionData H
local notation "blocks" => paperAtomMap blockMap
local notation "mods" => crtModuli paperM0 blocks paperTail
local notation "hc" => index_coprime_block D
local notation "PI" => FiniteLaw.uniform PhysicalQueryIndices

/-- The sites on which the normalized increment moment has already been proved from the physical records. -/
def upperOrTail (L : ℕ) (b : ScaleAtom L) : Prop :=
  (∃ j : PaperJt L, b = .inr j) ∨ (∃ j : UpperPrice.UpperBlock, b = upperAtom L j)

variable (L : ℕ) (Es : Finset (ScaleAtom L))
  (Λ : ∀ b, AtomMeasure paperM0 blocks paperTail L b)

/-- Uniformly fill the unselected coordinates after transporting the actual chosen records to
the cyclic residue alphabet. Only the selected coordinates occur in the fibre density. -/
noncomputable def selectedFibreWeight :=
  liftWeight Es (selectedWeight Es (crtLaws blocks (prefix_pairwise (fun _ _ h => paper_hcopE L _ _ h)) L Λ))
    (uniformRest (Xa := fun b => ZMod (mods L b)) Es)

/-- The three physical increments used by the matching and wrapping envelopes. -/
def productionChangeAt (L : ℕ) (b : ScaleAtom L) (K : AtomMeasure paperM0 blocks paperTail L b) : Prop :=
  K = TheoremCBlock.Structured.wrapInc (productionData H) L b ∨
  K = TheoremCBlock.Structured.envIncL (productionData H) L b ∨
  K = TheoremCBlock.Structured.envIncR (productionData H) L b

variable (hEs : ∀ b ∈ Es, upperOrTail L b)
  (hΛ : ∀ b ∈ Es, productionChangeAt H L b (Λ b))
  (hpos : 0 < totalVariation (selectedFibreWeight L Es Λ))

include H hEs hΛ in
/-- Unit mixed moment on the full cyclic label space for any such physical selection. -/
theorem selected_fibre_moment :
    MixedLpBound (variationLaw (selectedFibreWeight L Es Λ) hpos) (72/params.densityExponent) 1 := by
  apply mixedLpBound_liftWeight_uniform Es _ (by simpa only [selectedFibreWeight,totalVariation_liftWeight] using hpos)
    (by norm_num [params]) _ hpos
  apply mixedLpBound_selectedWeight Es _ (by norm_num [params])
  · intro b hb
    apply mixedLpBound_variationLaw_pull (crtAtomEquiv blocks _ L b.1) (Λ b.1) _ hb
    rcases b with ⟨b,hem⟩
    rcases hEs b hem with ⟨j,rfl⟩ | ⟨j,rfl⟩
    · exact production_tail_moments H L j _ (hΛ _ hem)
    · exact production_upper_moments H L j _ (hΛ _ hem)

include H in
private theorem selected_coprime (j : Chamber → QueryDepth paperPr paperH) (e : Chamber) :
    (revealedModulus blockScale paperPr paperH (j e)).Coprime (∏ i ∈ Es, mods L i) :=
  Nat.Coprime.prod_right fun i _ => Nat.Coprime.coprime_dvd_left (revealedModulus_dvd (j e))
    (DensityChain.hcopM_of_data D L i)

variable (hL : 1 ≤ L) (B : Finset ℤ) (hB : B ⊆ Icc 1 ((blockScale * L : ℕ) : ℤ))
  (ha : 0 < density (blockScale*L) B) (u : Chamber → reservedCut.Half) (hu : Injective u)

local notation "μ" => variationLaw (selectedFibreWeight L Es Λ) hpos

include hEs hΛ hL hB ha hu

/-- Actual normalized fibre products on random intervals retain the six conductor prices. -/
theorem selected_fibre_price_uniform :
    physicalQueryLaw.expect (fun j => (PI).expect (fun ω => fibrePrice (mods L) Es μ L B (envSlots hc u L j ω))) ≤
      ((stepR (mods L) Es 1 : ℕ) : ℝ)^decay * paperRIAt decay ^ Fintype.card Chamber :=
  fibre_price_uniform _ Es _ hc u hu hL B hB ha (selected_coprime H L Es)
    (selected_fibre_moment H L Es Λ hEs hΛ hpos)

/-- Actual normalized fibre products on fixed intervals cost K^(2θ/72) per active query. -/
theorem selected_fibre_price_fixed (S : Finset Chamber) (t : ZMod blockScale) :
    physicalQueryLaw.expect (fun j => (PI).expect (fun ω => fibrePrice (mods L) Es μ L B (fixSlots hc u L S t j ω))) ≤
      ((stepR (mods L) Es 1 : ℕ) : ℝ)^decay * ((blockScale:ℝ)^(params.densityExponent/36)*paperRIAt decay)^S.card :=
  fibre_price_fixed _ Es _ hc u hu hL B hB ha (selected_coprime H L Es)
    (selected_fibre_moment H L Es Λ hEs hΛ hpos) S t

end Sarkozy.RecordInduction.Selected.Repair
