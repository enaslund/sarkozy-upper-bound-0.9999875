module

public import Supplement.PhysicalSelectedFiniteUpperExcessGram
public import Supplement.PhysicalSelectedFiniteUpperChannelProducts

/-! Closed finite scalar for the actual nonempty positive excess after
removing all-raw words, at both Gram and reserved prices. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.FiniteUpper

open Filter Sarkozy.FirstStagePaper Sarkozy.PaperFrame Sarkozy.Functional Sarkozy.FourierArithmetic Sarkozy.Structured Finset Sarkozy.BlockFrame Sarkozy.MainAnchor Sarkozy.BlockAnchor Sarkozy.MainTarget
  Sarkozy.CancellationSteps Sarkozy.PartVLaws Sarkozy.PartV Sarkozy.TheoremC Sarkozy.BlockSpecPaper
  Sarkozy.RecordInduction.BlockClosing Sarkozy.Functional Sarkozy.Comparison Sarkozy.RecordExpansion
  Sarkozy.RecordInduction.Production Sarkozy.Variance Sarkozy.FirstStagePaper Sarkozy.MiddleRefinement
  Sarkozy.EnvelopeEnergiesPaper Sarkozy.TheoremCBlock ChosenMiddle
open Sarkozy.IndexSupport Sarkozy.DensityChain2 Sarkozy.DensityChain Sarkozy.EnvelopeInputs
open Classical
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1024
open Sarkozy.BracketEnergy Sarkozy.RecordExpansion.Choice

set_option synthInstance.maxSize 1024
set_option maxRecDepth 512
set_option maxHeartbeats 40000
set_option synthInstance.maxHeartbeats 2000

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A) (g : FoldGrams hW A) {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (prefixOnly (refinementOfMiddle (U.toPrefix (hMR := hMR) (hFour := hFour) prices)
    (signedMiddleRefinements (hMR := hMR) (hFour := hFour) U (sideInputs hW A g)))) d)

local notation "D" => productionData H
local notation "AtomLaw" => TheoremCBlock.AtomMeasure paperM0 (paperAtomMap blockMap) paperTail
local notation "Fₗ" => blockLift paperM0 (paperAtomMap blockMap) paperTail



local notation "mods" => crtModuli paperM0 (paperAtomMap blockMap) paperTail
local notation "M₀" => modulus paperPr paperH
local notation "Qc" => cliqueConstant paperM0 paperEP

open RecordMixture
local instance : Nonempty ChangeType := ⟨.sym⟩
set_option maxRecDepth 4096
set_option maxHeartbeats 25000
set_option linter.constructorNameAsVariable false


noncomputable def fullChangePrice (L : ℕ) (a : ScaleAtom L) (e : ChangeType) :=
  mass (fullPacket H L a e)*((leastSquare (mods L a):ℕ):ℝ)^decay

noncomputable def rawChangePrice (L : ℕ) (a : ScaleAtom L) (e : ChangeType) :=
  mass (rawChange H L a e)*((leastSquare (mods L a):ℕ):ℝ)^decay

attribute [local irreducible] rawChange fullPacket sites middleSites

private theorem linear_split {Y : Type} [Fintype Y] (F R : SlotMeasure Y) (q : ℝ) :
    mass (F-R)*q+mass R*q=mass F*q := by
  change (F-R) (fun _=>1)*q+R (fun _=>1)*q=F (fun _=>1)*q
  rw [LinearMap.sub_apply];ring

private theorem site_split {Y : Type} [Fintype Y] (F R : ChangeType → SlotMeasure Y) (q : ℝ) (e : ChangeType) :
    let c := fun t : ChangeType × Bool=>mass (if t.2 then F t.1-R t.1 else R t.1)*q
    c (e,true)+c (e,false)=mass (F e)*q ∧ c (e,false)=mass (R e)*q := by
  dsimp only
  simp only [ite_true,Bool.false_eq_true,ite_false]
  exact ⟨linear_split _ _ _, trivial⟩

private theorem rates (L : ℕ) (a : ScaleAtom L) (e : ChangeType) :
    channelPrice U g H L a (e,true)+channelPrice U g H L a (e,false)=fullChangePrice U g H L a e ∧
      channelPrice U g H L a (e,false)=rawChangePrice U g H L a e :=
  site_split (fullPacket H L a) (rawChange H L a) (((leastSquare (mods L a):ℕ):ℝ)^decay) e

private theorem scalar_rates {J : Type} [Fintype J] [DecidableEq J] (S : Finset J)
    (p : J → ChangeType × Bool → ℝ) (b : J → ℝ) (f r : J → ChangeType → ℝ)
    (eqs : ∀a e,p a (e,true)+p a (e,false)=f a e ∧ p a (e,false)=r a e) :
    (∑o∈univ.filter (signedMaskSelection S (univ.erase (fun _=>false))),reservedWeight p b o)=
      orientedSeries S b f-orientedSeries S b r := by
  have fullsum := excess_scalar p b (touchingEven S)
  have full : (fun a e=>p a (e,true)+p a (e,false))=f := funext fun a=>funext (fun e=>(eqs a e).1)
  have raw : (fun a e=>p a (e,false))=r := funext fun a=>funext (fun e=>(eqs a e).2)
  rw [full,raw] at fullsum
  unfold orientedSeries
  refine (sum_congr ?_ (fun _ _=>rfl)).trans fullsum
  ext o
  simp only [signedMaskSelection,mem_filter]

theorem excess_series (L : ℕ) (b : ScaleAtom L → ℝ) :
    (∑o∈univ.filter (selectedChannel L (univ.erase (fun _=>false))),reservedWeight (channelPrice U g H L) b o)=
      orientedSeries (sites L) b (fullChangePrice U g H L)-orientedSeries (sites L) b (rawChangePrice U g H L) :=
  scalar_rates (sites L) (channelPrice U g H L) b (fullChangePrice U g H L) (rawChangePrice U g H L) (rates U g H L)

/-- No channel-label or raw/excess mask enumeration occurs in this exact price. -/
theorem excessPrice_eq (L : ℕ) :
    excessPrice U g H L =
      (D).GB.Rerr*(orientedSeries (sites L) (fun _=>1) (fullChangePrice U g H L)-
        orientedSeries (sites L) (fun _=>1) (rawChangePrice U g H L))+
      (orientedSeries (sites L) (fun a=>1+(D).GB.uprice L a) (fullChangePrice U g H L)-
        orientedSeries (sites L) (fun a=>1+(D).GB.uprice L a) (rawChangePrice U g H L)) := by
  unfold excessPrice maskReservedPrice maskGramPrice
  refine congrArg₂ (·+·) (congrArg ((D).GB.Rerr*·) ?_) (excess_series U g H L _)
  have h := excess_series U g H L (fun _=>1)
  simpa only [reserved_one] using h

end Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
