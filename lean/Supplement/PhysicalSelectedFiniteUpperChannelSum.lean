module

public import Supplement.PhysicalSelectedFiniteUpperChannelWords
public import Supplement.PhysicalSelectedTaggedTensors

/-! Each physical raw/excess choice contributes exactly one colored word.
A mask that attempts to change an unchanged site has zero tensor law. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.FiniteUpper

open Sarkozy.Structured Finset Sarkozy.BlockFrame Sarkozy.MainAnchor Sarkozy.BlockAnchor Sarkozy.MainTarget
  Sarkozy.CancellationSteps Sarkozy.PartVLaws Sarkozy.PartV Sarkozy.TheoremC Sarkozy.BlockSpecPaper
  Sarkozy.RecordInduction.BlockClosing Sarkozy.Functional Sarkozy.Comparison Sarkozy.RecordExpansion
  Sarkozy.RecordInduction.Production Sarkozy.Variance Sarkozy.FirstStagePaper Sarkozy.MiddleRefinement
  Sarkozy.EnvelopeEnergiesPaper Sarkozy.TheoremCBlock ChosenMiddle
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


attribute [local irreducible] rawChange fullPacket sites touchingEven

private theorem unsupported_sites {J : Type} {κ : J → Option ChangeType} {m : J → Bool} (off : ¬onChanged κ m) :
    ∃a,m a=true ∧ κ a=none := by
  rw [onChanged] at off
  obtain ⟨a,h⟩ := not_forall.mp off
  obtain ⟨t,n⟩ := not_imp.mp h
  exact ⟨a,t,by cases he : κ a with
                 | none => rfl
                 | some e => exact (n (by rw [he];rfl)).elim⟩

theorem unsupported_piece (L : ℕ) (B : Finset ℤ) (bg : ∀a,AtomLaw L a)
    (κ : ScaleAtom L → Option ChangeType) (m : ScaleAtom L → Bool) (off : ¬onChanged κ m) :
    excessPiece U g H L B bg κ m=0 := by
  obtain ⟨a,yes,no⟩ := unsupported_sites off
  let Q (i : ScaleAtom L) := if m i then comparisonPacket H L bg i (κ i)-rawEntry H L bg i (κ i) else rawEntry H L bg i (κ i)
  have zero : Q a=0 := by simp only [Q,yes,ite_true,no,comparisonPacket,rawEntry,sub_self]
  change diagonalIntegral (tensorLaw Q) (Fₗ L B)=0
  rw [tensorLaw_eq_zero_of_factor Q a zero]
  rfl

private theorem split_slot {Y : Type} [Sub Y] (F R : ChangeType → Y) (b : Y)
    (e : Option ChangeType) (z : Bool) (active : z=true → e.isSome=true) :
    (if z then e.elim b F-e.elim b R else e.elim b R)=
      (e.map (fun s=>(s,z))).elim b (fun t=>if t.2 then F t.1-R t.1 else R t.1) := by
  cases e with
  | some s => rfl
  | none =>
    cases z with
    | false => rfl
    | true => exact (Bool.false_ne_true (active rfl)).elim

variable {I₀ : PrefixFamily hW hMR hFour A} {G₀ : Refinement I₀.toFamily}

private theorem packet_option (C₀ : ComplementBounds (prefixOnly G₀) d) (L : ℕ) (bg : ∀a,AtomLaw L a) (a : ScaleAtom L) (e : Option ChangeType) :
    comparisonPacket C₀ L bg a e=e.elim (bg a) (fullPacket C₀ L a) := by cases e <;> rfl

private theorem raw_option (C₀ : ComplementBounds (prefixOnly G₀) d) (L : ℕ) (bg : ∀a,AtomLaw L a) (a : ScaleAtom L) (e : Option ChangeType) :
    rawEntry C₀ L bg a e=e.elim (bg a) (rawChange C₀ L a) := by
  cases e with
  | none => exact (rawEntry.eq_1 C₀ L bg a).trans (Option.elim_none (bg a) (rawChange C₀ L a)).symm
  | some e => exact (rawEntry.eq_2 C₀ L bg a e).trans (Option.elim_some (bg a) (rawChange C₀ L a) e).symm

private theorem tagged_option {J T : Type} {X : J → Type} [∀a,Fintype (X a)]
    (Q : ∀a,T → SlotMeasure (X a)) (b : ∀a,SlotMeasure (X a)) (o : J → Option T) (a : J) :
    RecordMixture.taggedEntry Q b o a=(o a).elim (b a) (Q a) := by cases h : o a <;> simp only [RecordMixture.taggedEntry,h] <;> rfl

private theorem joined_slot (L : ℕ) (bg : ∀a,AtomLaw L a) (κ : ScaleAtom L → Option ChangeType)
    (m : ScaleAtom L → Bool) (hm : onChanged κ m) (a : ScaleAtom L) :
    (if m a then comparisonPacket H L bg a (κ a)-rawEntry H L bg a (κ a) else rawEntry H L bg a (κ a))=
      RecordMixture.taggedEntry (signedChannel U g H L) bg (joinChannel κ m) a := by
  rw [packet_option H,raw_option H,tagged_option]
  exact split_slot (fullPacket H L a) (rawChange H L a) (bg a) (κ a) (m a) (hm a)

theorem joined_energy (L : ℕ) (B : Finset ℤ) (bg : ∀a,AtomLaw L a)
    (κ : ScaleAtom L → Option ChangeType) (m : ScaleAtom L → Bool) (hm : onChanged κ m) :
    excessPiece U g H L B bg κ m=
       RecordMixture.taggedEnergy (signedChannel U g H L) bg (Fₗ L B) (joinChannel κ m) := by
  unfold excessPiece RecordMixture.taggedEnergy
  exact congrArg (fun v : ∀a,AtomLaw L a => diagonalIntegral (tensorLaw v) (Fₗ L B)) (funext (joined_slot U g H L bg κ m hm))

private theorem sum_supported {J : Type} [Fintype J] (M : Finset (J → Bool)) (κ : J → Option ChangeType)
    (f : (J → Bool) → ℝ) (z : ∀m,¬onChanged κ m → f m=0) : ∑m∈M,f m=∑m∈M.filter (onChanged κ),f m := by
  symm
  apply sum_subset (filter_subset ..)
  intro m mem off
  exact z m (fun h=>off (mem_filter.mpr ⟨mem,h⟩))

/-- Exact summation for any selection of masks and original CP4 orientations. -/
theorem sum_mask_energy (L : ℕ) (B : Finset ℤ) (bg : ∀a,AtomLaw L a)
    (W : Finset (ScaleAtom L → Option ChangeType)) (M : Finset (ScaleAtom L → Bool)) :
    (∑κ∈W,∑m∈M,excessPiece U g H L B bg κ m)=
      ∑o∈univ.filter (fun o=>signedProjection o∈W ∧ excessMask o∈M),
        RecordMixture.taggedEnergy (signedChannel U g H L) bg (Fₗ L B) o := by
  rw [←sum_channel_words W M]
  apply sum_congr rfl
  intro κ _
  rw [sum_supported M κ _ (unsupported_piece U g H L B bg κ)]
  exact sum_congr rfl fun m hm=>joined_energy U g H L B bg κ m (mem_filter.mp hm).2

theorem completeCost_masks (L : ℕ) (B : Finset ℤ) (bg : ∀a,AtomLaw L a) :
    completeCost H L B bg=∑κ∈touchingEven (sites L),∑m,excessPiece U g H L B bg κ m := by
  unfold completeCost
  apply sum_congr rfl
  intro κ _
  let R (a : ScaleAtom L) := rawEntry H L bg a (κ a)
  let E (a : ScaleAtom L) := comparisonPacket H L bg a (κ a)-R a
  have site (a) : comparisonPacket H L bg a (κ a)=R a+E a := by unfold E;abel
  unfold packedEnergy
  rw [funext site,tensorLaw_add_eq_sum,diagonalIntegral_sum]
  rfl

end Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
