module

public import Supplement.PhysicalSelectedFiniteUpperExteriorExcess
import all Supplement.PhysicalSelectedFiniteUpperRawMoments

/-! All four submeasures obtained by splitting the two actual CP4
orientations have a unit normalized moment, and their total fits the
one physical site budget used in the density and Gram estimates. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.FiniteUpper

open Finset Sarkozy.TheoremC Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor
  Sarkozy.MainAnchor Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.PartV Sarkozy.BlockSpecPaper
  Sarkozy.RecordInduction.BlockClosing Sarkozy.RecordInduction.Production Sarkozy.Structured Sarkozy.Comparison
  Sarkozy.RecordExpansion Sarkozy.RecordExpansion.Choice Sarkozy.Variance
  Sarkozy.FirstStagePaper Sarkozy.TheoremCBlock Sarkozy.PartVRecords Sarkozy.Labellings
  Sarkozy.SignedComponents Sarkozy.MiddleComparison Sarkozy.MiddleRefinement ChosenMiddle
  Sarkozy.EnvelopeEnergiesPaper Sarkozy.EnvelopeInputs Sarkozy.DensityMoments Sarkozy.DensityUpgrade Sarkozy.DensityChain
  Sarkozy.UpperComparison Sarkozy.EnvelopesPaper Sarkozy.ComparisonLawPaper Sarkozy.CliqueDeletion
  Sarkozy.RecordInduction.ClosedClique Sarkozy.RecordInduction.TailIdentification Sarkozy.TailPrices
open Classical
set_option synthInstance.maxSize 1024
set_option maxRecDepth 16384
set_option exponentiation.threshold 1024
set_option maxHeartbeats 650000

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A) (g : FoldGrams hW A) {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (prefixOnly (refinementOfMiddle (U.toPrefix (hMR := hMR) (hFour := hFour) prices)
    (signedMiddleRefinements (hMR := hMR) (hFour := hFour) U (sideInputs hW A g)))) d)

local notation "D" => productionData H
local notation "AtomLaw" => TheoremCBlock.AtomMeasure paperM0 (paperAtomMap blockMap) paperTail

attribute [local irreducible] fullPacket rawChange sites middleSites blockSites
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 80000

theorem excessChange_data (L : ℕ) (a : ScaleAtom L) (e : ChangeType) :
    IsPositiveRecord (fullPacket H L a e-rawChange H L a e) ∧
      RecordMoment (fullPacket H L a e-rawChange H L a e) params.densityExponent := by
  by_cases mid : a∈middleSites L
  · exact middle_excess_data U g H L a mid e
  rw [rawChange,ite_eq_right mid]
  by_cases up : a∈sites L
  · rw [ite_eq_left up,sub_self]
    exact ⟨isPositiveRecord_zero,fun h => (lt_irrefl _ h).elim⟩
  rw [ite_eq_right up,sub_zero]
  refine ⟨fullPacket_isPositive H L a e,?_⟩
  rcases a with (q|b)|j
  · exact clique_packet_moment H L q e
  · exfalso
    apply mid
    rw [middleSites]
    refine mem_sdiff.mpr ⟨?_,up⟩
    rw [blockSites]
    exact mem_map.mpr ⟨b,mem_univ _,rfl⟩
  · exact tail_packet_recordMoment H L j e

noncomputable def signedChannel (L : ℕ) (a : ScaleAtom L) (t : ChangeType × Bool) : AtomLaw L a :=
  if t.2 then fullPacket H L a t.1-rawChange H L a t.1 else rawChange H L a t.1

theorem signedChannel_data (L : ℕ) (a : ScaleAtom L) (t : ChangeType × Bool) :
    IsPositiveRecord (signedChannel U g H L a t) ∧ RecordMoment (signedChannel U g H L a t) params.densityExponent := by
  unfold signedChannel
  split_ifs
  · exact excessChange_data U g H L a t.1
  · exact rawChange_data U g H L a t.1

private theorem split_mass {Y : Type} [Fintype Y] (F R : ChangeType → SlotMeasure Y) :
    (∑t : ChangeType × Bool,mass (if t.2 then F t.1-R t.1 else R t.1))=mass (F .sym)+mass (F .skew) := by
  rw [Fintype.sum_prod_type,sum_changeType]
  simp only [Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false]
  have eval (e : ChangeType) : mass (F e-R e)+mass (R e)=mass (F e) := by
    change (F e-R e) (fun _=>1)+(R e) (fun _=>1)=F e (fun _=>1)
    rw [LinearMap.sub_apply,sub_add_cancel]
  rw [eval,eval]

theorem sum_channel_mass (L : ℕ) (a : ScaleAtom L) :
    (∑t : ChangeType × Bool,mass (signedChannel U g H L a t))=
      (∑t,(D).CL.πt L a t .sym)+(∑t,(D).CL.πt L a t .skew) :=
  (split_mass (fullPacket H L a) (rawChange H L a)).trans
    (congrArg₂ (·+·) (full_mass U g H L a .sym) (full_mass U g H L a .skew))

theorem sum_channel_mass_cap (L : ℕ) (a : ScaleAtom L) :
    (∑t : ChangeType × Bool,mass (signedChannel U g H L a t)) ≤ LargeSums.incPrice (D) L a := by
  rw [sum_channel_mass U g H]
  let p := (D).CL.π L
  have ones (e : ChangeType) : (∑t,(D).CL.πt L a t e) ≤ ∑t,p a t e := sum_le_sum fun t _ =>
    le_mul_of_one_le_right ((D).CL.πt_nonneg L a t e) ((D).one_le_selectionFactor (by norm_num [decay]) L a)
  have hL := TheoremCBlock.Structured.envPriceL_nonneg (D) L a
  have hR := TheoremCBlock.Structured.envPriceR_nonneg (D) L a
  refine (add_le_add (ones .sym) (ones .skew)).trans ?_
  change symTotal p a+skewTotal p a ≤ symTotal p a+skewTotal p a+_+_
  linarith only [hL,hR]

end Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
