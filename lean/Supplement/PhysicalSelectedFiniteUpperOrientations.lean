module

public import Supplement.PhysicalSelectedFiniteUpperPackets

/-! Sum all actual upper record labels at each fixed symmetric or skew
orientation before applying the packet moment. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.FiniteUpper

open Finset Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.TheoremC Sarkozy.BlockSpecPaper Sarkozy.UpperComparison
  Sarkozy.FirstStagePaper Sarkozy.MainAnchor Sarkozy.BlockAnchor Sarkozy.CancellationSteps Sarkozy.MainTarget
  Sarkozy.RecordExpansion Sarkozy.RecordExpansion.Choice Sarkozy.BlockFrame Sarkozy.PartVRecords Sarkozy.Variance
  Sarkozy.Functional Sarkozy.TheoremCBlock Sarkozy.BracketEnergy Sarkozy.MiddleRefinement
  Sarkozy.RecordInduction.BlockClosing Sarkozy.RecordInduction.Production Sarkozy.EnvelopeEnergiesPaper ChosenMiddle

set_option maxRecDepth 8192
set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 1024

def orientation {J : Type} {T : J → Type} (ω : Choice T) : J → Option ChangeType :=
  fun a => (ω a).map Prod.snd

def markedSites {J : Type} [Fintype J] (κ : J → Option ChangeType) := univ.filter fun a => (κ a).isSome

def skewSites {J : Type} [Fintype J] (κ : J → Option ChangeType) := univ.filter fun a => κ a=some .skew

theorem orientation_support {J : Type} [Fintype J] {T : J → Type} (ω : Choice T) :
    markedSites (orientation ω)=ω.support := by
  classical
  ext a
  cases h : ω a <;> simp [markedSites,orientation,Choice.support,h]

theorem orientation_skews {J : Type} [Fintype J] {T : J → Type} (ω : Choice T) :
    (skewSites (orientation ω)).card=skewCount ω := by
  unfold skewSites skewCount
  apply congrArg Finset.card
  ext a
  simp only [mem_filter,mem_univ,true_and]
  cases h : ω a with
  | none => simp [orientation,h,isSkewEntry]
  | some p => obtain ⟨t,e⟩ := p; cases e <;> simp [orientation,h,isSkewEntry]

def groupSlot {T Z : Type} [Fintype T] [AddCommMonoid Z] (M : Option (T × ChangeType) → Z) : Option ChangeType → Z
  | none => M none
  | some e => ∑ t,M (some (t,e))

private theorem sum_local {T Z : Type} [Fintype T] [AddCommMonoid Z]
    (M : Option (T × ChangeType) → Z) (e : Option ChangeType) :
    (∑ o∈univ.filter (fun o : Option (T × ChangeType) => o.map Prod.snd=e),M o) =
      groupSlot M e := by
  classical
  cases e <;> simp [groupSlot,sum_filter,Fintype.sum_option,Fintype.sum_prod_type]

/-- Disintegrate the tensor over the change type at each site. A missing
record is counted once. No distinct physical records of the same type
are identified before their measures have been added. -/
theorem orientation_tensor {J : Type} [Fintype J] [DecidableEq J] {T X : J → Type}
    [∀ a,Fintype (T a)] [∀ a,Fintype (X a)] [∀ a,DecidableEq (X a)]
    (M : ∀ a,Option (T a × ChangeType) → SlotMeasure (X a)) (κ : J → Option ChangeType) :
    tensorLaw (fun a => groupSlot (M a) (κ a)) =
      ∑ ω∈univ.filter (fun ω : Choice T => orientation ω=κ),tensorLaw fun a => M a (ω a) := by
  classical
  refine (congrArg tensorLaw (funext fun a => (sum_local (M a) (κ a)).symm)).trans ?_
  simp only [sum_filter,tensorLaw_sum]
  apply sum_congr rfl
  intro ω _
  by_cases h : orientation ω=κ
  · rw [ite_eq_left h]
    exact congrArg tensorLaw (funext fun a => ite_eq_left (congrFun h a))
  · rw [ite_eq_right h]
    obtain ⟨a,ha⟩ := not_forall.mp (fun q => h (funext q))
    exact tensorLaw_eq_zero_of_factor _ a (ite_eq_right ha)

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A) (g : FoldGrams hW A) {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (prefixOnly (refinementOfMiddle (U.toPrefix (hMR := hMR) (hFour := hFour) prices)
    (signedMiddleRefinements (hMR := hMR) (hFour := hFour) U (sideInputs hW A g)))) d)

local notation "D" => productionData H
local notation "AtomLaw" => TheoremCBlock.AtomMeasure paperM0 (paperAtomMap blockMap) paperTail
local notation "Fₗ" => blockLift paperM0 (paperAtomMap blockMap) paperTail

/-- Each marked upper site carries the entire diagonal packet of its
selected sign. Active middle sites keep their oriented physical laws. -/
noncomputable def packetRecord (left : Bool) (L : ℕ) (κ : ScaleAtom L → Option ChangeType)
    (σ : ScaleAtom L → MeanSupport.Coarse) (j : ScaleAtom L → Fin 2) (a : ScaleAtom L) : AtomLaw L a :=
  match κ a with
  | some e => diagonalPacket H L a e
  | none => meanOrientedRecord U g H left L a (σ a) (j a)

noncomputable def packetEnergy (left : Bool) (L : ℕ) (B : Finset ℤ) (κ : ScaleAtom L → Option ChangeType)
    (σ : ScaleAtom L → MeanSupport.Coarse) (j : ScaleAtom L → Fin 2) :=
  diagonalIntegral (tensorLaw (packetRecord U g H left L κ σ j)) (Fₗ L B)

/-- Equality on the actual records. Grouping sums every record label
with the prescribed orientation at every upper site. -/
theorem packetEnergy_eq (left : Bool) (L : ℕ) (B : Finset ℤ) (κ : ScaleAtom L → Option ChangeType)
    (hu : markedSites κ ⊆ sites L) (f : ScaleAtom L → Bool) (middle : ∀ a,f a=true → a∈middleSites L)
    (σ : ScaleAtom L → MeanSupport.Coarse) (fit : MeanSupport.Fits f σ)
    (j : ScaleAtom L → Fin 2) (valid : MeanOrientationFits σ j) :
    packetEnergy U g H left L B κ σ j =
      ∑ ω∈univ.filter (fun ω : Choice ((D).CL.T L) => orientation ω=κ),
        mixedOrientedEnergy U g H left L B ω σ j := by
  classical
  let M (a : ScaleAtom L) (o : Option ((D).CL.T L a × ChangeType)) : AtomLaw L a :=
    if σ a=.inactive then
      if j a=0 then entryFactor ((D).R.law paperTail L a) (letter H .left L a) o else 0
    else meanOrientedRecord U g H left L a (σ a) (j a)
  have bg (a : ScaleAtom L) : (if a∈middleSites L then (D).R.law paperTail L a else (D).GB.N₀ L a) = (D).R.law paperTail L a := by
    by_cases h : a∈middleSites L
    · exact ite_eq_left h
    · rw [ite_eq_right h,outside_reference H L a h]
  have same (ω : Choice ((D).CL.T L)) (a : ScaleAtom L) :
      M a (ω a) = mixedOrientedRecord U g H left L ω a (σ a) (j a) := by
    simp only [M,mixedOrientedRecord,outside,bg]
  have siteLaw (a : ScaleAtom L) : packetRecord U g H left L κ σ j a =
      groupSlot (M a) (κ a) := by
    cases he : κ a with
    | none =>
      by_cases hi : σ a=.inactive
      · simp only [groupSlot,packetRecord,he,M,hi,meanOrientedRecord,ite_true,entryFactor]
      · simp only [groupSlot,packetRecord,he,M,ite_eq_right hi]
    | some e =>
      have up : a∈sites L := hu (by simp [markedSites,he])
      have hf : f a=false := by
        cases h : f a with
        | false => rfl
        | true => exact False.elim ((mem_sdiff.mp (middle a h)).2 up)
      have hi := (fit a).mpr hf
      simp only [groupSlot,packetRecord,he,M,hi,valid a (Or.inl hi),ite_true,entryFactor,diagonalPacket]
  rw [packetEnergy,funext siteLaw,orientation_tensor M κ,diagonalIntegral_sum]
  exact sum_congr rfl fun ω _ => congrArg (fun N => diagonalIntegral (tensorLaw N) (Fₗ L B)) (funext (same ω))

end Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
