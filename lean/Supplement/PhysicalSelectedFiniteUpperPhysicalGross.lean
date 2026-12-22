module

public import Supplement.PhysicalSelectedFiniteUpperUnframedGross
public import Supplement.PhysicalSelectedFiniteUpperPacketSeries
import all Supplement.PhysicalSelectedFiniteUpperPacketResidual

/-! Identify the unframed part of the physical comparison with the gross
diagonal whose parity-resolved mean subtraction is priced in §24a. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.FiniteUpper

open Finset Sarkozy.BlockFrame Sarkozy.MainAnchor Sarkozy.BlockAnchor Sarkozy.MainTarget
  Sarkozy.CancellationSteps Sarkozy.PartVLaws Sarkozy.PartV Sarkozy.TheoremC Sarkozy.BlockSpecPaper
  Sarkozy.RecordInduction.BlockClosing Sarkozy.Functional Sarkozy.Comparison Sarkozy.RecordExpansion
  Sarkozy.RecordInduction.Production Sarkozy.Variance Sarkozy.FirstStagePaper Sarkozy.MiddleRefinement
  Sarkozy.EnvelopeEnergiesPaper Sarkozy.TheoremCBlock ChosenMiddle
open Classical

set_option synthInstance.maxSize 1024
set_option maxRecDepth 16384
set_option linter.constructorNameAsVariable false
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1200000


private theorem mask_collapse {J : Type} [Fintype J] [DecidableEq J] (M : Finset J)
    (K : (J → Bool) → (J → MeanSupport.Coarse) → ℝ) :
    (∑f∈masks M,∑σ∈univ.filter (MeanSupport.Fits f),K f σ)=
      ∑σ∈univ.filter (fun s => supportedInside s M),K (shapeSupport σ) σ := by
  classical
  have accept (σ : J → MeanSupport.Coarse) : shapeSupport σ∈masks M ↔ supportedInside σ M := by
    simp only [masks,mem_filter,mem_univ,true_and,shapeSupport,decide_eq_true_eq,supportedInside]
  have fit (f : J → Bool) (σ : J → MeanSupport.Coarse) : MeanSupport.Fits f σ ↔ f=shapeSupport σ :=
    ⟨fun h => (shapeSupport_unique h).symm,fun h => h.symm ▸ fits_shapeSupport σ⟩
  simp only [sum_filter,fit]
  rw [sum_comm]
  apply sum_congr rfl
  intro σ _
  simp only [sum_ite_eq',accept]

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A) (g : FoldGrams hW A) {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (prefixOnly (refinementOfMiddle (U.toPrefix (hMR := hMR) (hFour := hFour) prices)
    (signedMiddleRefinements (hMR := hMR) (hFour := hFour) U (sideInputs hW A g)))) d)

local notation "D" => productionData H
local notation "AtomLaw" => TheoremCBlock.AtomMeasure paperM0 (paperAtomMap blockMap) paperTail
local notation "Fₗ" => blockLift paperM0 (paperAtomMap blockMap) paperTail


private theorem sum_upper_words (L : ℕ) (F : Choice ((D).CL.T L) → ℝ) :
    (∑u∈upperOnly (sites L),∑ω∈univ.filter (fun ω : Choice ((D).CL.T L) => orientation ω=u),F ω)=
      ∑ω∈words H L,F ω := by
  rw [sum_fiberwise_eq_sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext ω
  simp only [words,upperOnly,mem_filter,mem_univ,true_and,mem_erase,and_true,orientation_support,Choice.support_nonempty_iff]

private theorem physical_gross_fibre (left : Bool) (L : ℕ) (B : Finset ℤ)
    (u : ScaleAtom L → Option ChangeType) (hu : markedSites u⊆sites L)
    (σ : ScaleAtom L → MeanSupport.Coarse) (hm : supportedInside σ (middleSites L)) :
    (∑ω∈univ.filter (fun ω : Choice ((D).CL.T L) => orientation ω=u),
      unframedRate hW ω.skewCount (shapeSupport σ) σ*∑j,mixedOrientedEnergy U g H left L B ω σ j)=
      unframedGrossAt U g H left L B u σ := by
  have flag (a) : shapeSupport σ a=true → a∈middleSites L := fun ha => hm a (of_decide_eq_true ha)
  unfold unframedGrossAt
  apply sum_packet (fun ω : Choice ((D).CL.T L) => orientation ω=u) (MeanOrientationFits σ) _
    (fun ω j => mixedOrientedEnergy U g H left L B ω σ j) _ _
  · intro ω h
    rw [←orientation_skews,h]
  · exact fun ω j => mixed_energy_off U g H left L B ω σ j
  · exact fun j h => packetEnergy_eq U g H left L B u hu (shapeSupport σ) flag σ (fits_shapeSupport σ) j h

private theorem mem_upper_subset {J : Type} [Fintype J] [DecidableEq J] {s : Finset J} {u : J → Option ChangeType}
    (hu : u∈upperOnly s) : markedSites u⊆s := (mem_filter.mp hu).2.2

private theorem mem_shapes_supported {J : Type} [Fintype J] [DecidableEq J] (s : Finset J) {σ : J → MeanSupport.Coarse}
    (h : σ∈univ.filter (fun w => supportedInside w s)) : supportedInside σ s := (mem_filter.mp h).2

private theorem sum_subsets {X A S : Type} (W : Finset X) (U : Finset A) (T : Finset S) (fib : A → Finset X)
    (pay : X → S → ℝ) (cost : A → S → ℝ) (total : ∀g : X → ℝ,(∑u∈U,∑w∈fib u,g w)=∑w∈W,g w)
    (point : ∀u∈U,∀s∈T,(∑w∈fib u,pay w s)=cost u s) :
    (∑w∈W,∑s∈T,pay w s)=∑s∈T,∑u∈U,cost u s := by
  rw [sum_comm]
  apply sum_congr rfl
  intro s hs
  rw [←total]
  exact sum_congr rfl (fun u hu => point u hu s hs)

private theorem sum_supported {J X : Type} [Fintype J] [DecidableEq J] (M S : Finset J) (W : Finset X)
    (fib : (J → Option ChangeType) → Finset X) (pay : X → (J → MeanSupport.Coarse) → ℝ)
    (cost : (J → Option ChangeType) → (J → MeanSupport.Coarse) → ℝ)
    (total : ∀g : X → ℝ,(∑u∈upperOnly S,∑w∈fib u,g w)=∑w∈W,g w)
    (point : ∀u,markedSites u⊆S → ∀s,supportedInside s M → (∑w∈fib u,pay w s)=cost u s) :
    (∑w∈W,∑s∈univ.filter (fun z => supportedInside z M),pay w s)=
      ∑s∈univ.filter (fun z => supportedInside z M),∑u∈upperOnly S,cost u s :=
  sum_subsets W (upperOnly S) _ fib pay cost total
    (fun u hu σ hs => point u (mem_upper_subset hu) σ (mem_shapes_supported M hs))

attribute [local irreducible] upperOnly sites middleSites markedSites supportedInside unframedGrossAt mixedOrientedEnergy shapeSupport

theorem grossDiagonal_eq_unframed (left : Bool) (L : ℕ) (B : Finset ℤ) :
    grossDiagonal U g H left L B=unframedGross U g H left L B := by
  let F := fun (ω : Choice ((D).CL.T L)) (f : ScaleAtom L → Bool) (σ : ScaleAtom L → MeanSupport.Coarse) =>
    unframedRate hW ω.skewCount f σ*∑j,mixedOrientedEnergy U g H left L B ω σ j
  let s := middleSites L
  let patterns := univ.filter (fun σ : ScaleAtom L → MeanSupport.Coarse => supportedInside σ s)
  have fine (ω : Choice ((D).CL.T L)) : (∑f∈masks s,∑σ∈compatibleMeanChoices f,F ω f σ)=∑σ∈patterns,F ω (shapeSupport σ) σ :=
    mask_collapse s (F ω)
  change (∑ω∈words H L,∑f∈masks s,∑σ∈compatibleMeanChoices f,F ω f σ)=_
  rw [sum_congr rfl (fun ω _ => fine ω)]
  exact sum_supported (middleSites L) (sites L) (words H L)
    (fun u => univ.filter (fun ω : Choice ((D).CL.T L) => orientation ω=u))
    (fun ω σ => F ω (shapeSupport σ) σ) (unframedGrossAt U g H left L B)
    (sum_upper_words U g H L) (physical_gross_fibre U g H left L B)

theorem grossDiagonal_le_raw (left : Bool) (L : ℕ) (B : Finset ℤ) :
    grossDiagonal U g H left L B ≤ rawCost H L B ((D).GB.N₀ L) :=
  (grossDiagonal_eq_unframed U g H left L B).le.trans (unframedGross_le_raw U g H left L B)

end Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
