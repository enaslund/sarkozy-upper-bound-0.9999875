module

public import Supplement.PhysicalSelectedFiniteUpperChannelSum
public import Supplement.PhysicalSelectedTaggedGram
public import Supplement.PhysicalSelectedReservedGram

/-! All physical channels with a nonempty upper support are priced
before any scalar completion. The first-stage replacement counts a single
error across all eligible words of arbitrary tail support. -/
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
set_option maxHeartbeats 160000

/-- Project a signed, split word onto the comparison orientation and the
set of sites where the positive remainder, rather than the raw law, occurs. -/
def signedMaskSelection {J : Type} [Fintype J] [DecidableEq J] (S : Finset J) (M : Finset (J → Bool)) (o : J → Option (ChangeType × Bool)) :=
  signedProjection o∈touchingEven S ∧ excessMask o∈M

abbrev selectedChannel (L : ℕ) (M : Finset (ScaleAtom L → Bool)) := signedMaskSelection (sites L) M

noncomputable def maskCost (L : ℕ) (B : Finset ℤ) (bg : ∀a,AtomLaw L a) (M : Finset (ScaleAtom L → Bool)) :=
  ∑κ∈touchingEven (sites L),∑m∈M,excessPiece U g H L B bg κ m

noncomputable def channelPrice (L : ℕ) (a : ScaleAtom L) (t : ChangeType × Bool) :=
  mass (signedChannel U g H L a t)*((leastSquare (mods L a):ℕ):ℝ)^decay

noncomputable def maskGramPrice (L : ℕ) (M : Finset (ScaleAtom L → Bool)) :=
  (D).GB.Rerr*(∑o∈univ.filter (selectedChannel L M),partialWeight (channelPrice U g H L) o)

noncomputable def maskReservedPrice (L : ℕ) (M : Finset (ScaleAtom L → Bool)) :=
  ∑o∈univ.filter (selectedChannel L M),reservedWeight (channelPrice U g H L) (fun a=>1+(D).GB.uprice L a) o

theorem mask_tagged (L : ℕ) (B : Finset ℤ) (bg : ∀a,AtomLaw L a) (M : Finset (ScaleAtom L → Bool)) :
    maskCost U g H L B bg M=∑o∈univ.filter (selectedChannel L M),
      RecordMixture.taggedEnergy (signedChannel U g H L) bg (Fₗ L B) o := by
  unfold maskCost
  have h := sum_mask_energy U g H L B bg (touchingEven (sites L)) M
  refine h.trans (sum_congr ?_ (fun _ _=>rfl))
  ext o
  simp only [selectedChannel,signedMaskSelection,mem_filter]

private theorem selection_nonempty {J : Type} [Fintype J] [DecidableEq J] (S : Finset J) (M : Finset (J → Bool))
    (o : J → Option (ChangeType × Bool)) (h : signedMaskSelection S M o) : ∃a,(o a).isSome=true := by
  obtain ⟨hk,_⟩ := h
  rw [touchingEven] at hk
  obtain ⟨a,mark,_⟩ := not_disjoint_iff.mp (mem_filter.mp hk).2.1
  have active := (mem_filter.mp (show a∈univ.filter (fun i=>(signedProjection o i).isSome) from mark)).2
  refine ⟨a,?_⟩
  cases he : o a with
  | none => simp only [signedProjection,he,Option.map_none,Option.isSome_none,Bool.false_eq_true] at active
  | some t => rfl

theorem mask_gram_transfer :
    ∃ c : ℝ,0 ≤ c ∧ Param.AtCounterexamples params (D).Y (fun L B => ∀M,
      |maskCost U g H L B ((D).GB.N L) M-maskCost U g H L B ((D).GB.N₀ L) M| ≤
        ((1+scaleU blockScale M₀ Qc stageTau L)*(D).Y L B)*maskGramPrice U g H L M+remainder c L B) := by
  obtain ⟨c,hc,all⟩ := physical_tagged_background (T:=ChangeType × Bool) H
  refine ⟨c,hc,?_⟩
  filter_upwards [all] with L hL
  intro C hC hi B hB hY M
  have facts := signedChannel_data U g H L
  have h := hL C hC hi B hB hY (signedChannel U g H L) (selectedChannel L M) (fun a t=>(facts a t).1)
    (fun a t=>(facts a t).2) (sum_channel_mass_cap U g H L)
  rw [mask_tagged,mask_tagged,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (h.trans_eq ?_)
  unfold maskGramPrice channelPrice
  rw [mul_assoc]

theorem mask_reserved_energy :
    ∃ c : ℝ,0 ≤ c ∧ Param.AtCounterexamples params (D).Y (fun L B => ∀M,
      maskCost U g H L B ((D).GB.N₀ L) M ≤
        ((1+scaleU blockScale M₀ Qc stageTau L)*(D).Y L B)*maskReservedPrice U g H L M+remainder c L B) := by
  obtain ⟨c,hc,all⟩ := physical_reserved_tagged (T:=ChangeType × Bool) H
  refine ⟨c,hc,?_⟩
  filter_upwards [all] with L hL
  intro C hC hi B hB hY M
  have facts := signedChannel_data U g H L
  have h := hL C hC hi B hB hY (signedChannel U g H L) (selectedChannel L M) (selection_nonempty (sites L) M)
    (fun a t=>(facts a t).1) (fun a t=>(facts a t).2) (sum_channel_mass_cap U g H L)
  rw [mask_tagged]
  exact (sum_le_sum (fun o _=>le_abs_self _)).trans h

/-- The physical price of all positive comparison terms containing at
least one local remainder, after subtracting the genuine raw submeasures. -/
noncomputable def excessPrice (L : ℕ) :=
  let M := univ.erase (fun _ : ScaleAtom L=>false)
  maskGramPrice U g H L M+maskReservedPrice U g H L M

theorem excessCost_priced :
    ∃ c : ℝ,0 ≤ c ∧ Param.AtCounterexamples params (D).Y (fun L B =>
      excessCost U g H L B ((D).GB.N L) ≤
        ((1+scaleU blockScale M₀ Qc stageTau L)*(D).Y L B)*excessPrice U g H L+remainder c L B) := by
  obtain ⟨c,hc,gram⟩ := mask_gram_transfer U g H
  obtain ⟨d,hd,paid⟩ := mask_reserved_energy U g H
  refine ⟨c+d,add_nonneg hc hd,?_⟩
  filter_upwards [gram,paid] with L hL pL
  intro C hC hi B hB hY
  let M := univ.erase (fun _ : ScaleAtom L=>false)
  have h := (le_abs_self _).trans (hL C hC hi B hB hY M)
  have p := pL C hC hi B hB hY M
  change maskCost U g H L B ((D).GB.N L) M ≤ _ 
  unfold excessPrice
  rw [mul_add,JointClosing.remainder_add]
  linarith only [h,p]

end Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
