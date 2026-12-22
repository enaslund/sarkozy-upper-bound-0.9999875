module

public import Supplement.PhysicalSelectedMiddleMatchingBackgroundSites
public import Supplement.PhysicalSelectedJointSingletonSite

/-! Symmetry certificates on the actual global comparison's atom laws, the
complete Gram background and the invariant component of its middle blocks. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.MatchingStar
open Finset Sarkozy.TheoremC Sarkozy.TheoremCBlock Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.PartVRecords
  Sarkozy.BlockSpecPaper Sarkozy.BlockFrame Sarkozy.GramBracketPaper Sarkozy.CancellationSteps Sarkozy.MainAnchor
  Sarkozy.MainTarget Sarkozy.FirstStagePaper Sarkozy.BlockAnchor Sarkozy.RecordInduction.BlockClosing
  Sarkozy.RecordInduction.Production Sarkozy.Structured Sarkozy.Comparison Sarkozy.ClassData
  Sarkozy.MiddleRefinement Sarkozy.MiddleComparison Sarkozy.EnvelopeSteps Sarkozy.Envelopes ChosenMiddle MatchingPair

set_option synthInstance.maxSize 1024
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

local notation "blocks" => paperAtomMap blockMap

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A)
variable {G : Refinement (U.toPrefix (hMR:=hMR) (hFour:=hFour) prices).toFamily} {d : LedgerInputs.Channel→ℝ}
  (H : ComplementBounds (I:=(U.toPrefix (hMR:=hMR) (hFour:=hFour) prices).toFamily)
    (prefixOnly (I:=U.toPrefix (hMR:=hMR) (hFour:=hFour) prices) G) d)
local notation "D" => productionData H

theorem production_reference_moves (L : ℕ) (a : ScaleAtom L) (k : Fin 6) :
    slotPush (slotEquiv k) ((D).R.law paperTail L a)=(D).R.law paperTail L a := by
  rcases a with (q|b)|j
  · exact clique_background q k
  · exact spec_reference_invariant hW b (spec A hW b) k
  · exact tail_background (paperTail L j) k

theorem production_gram_moves (L : ℕ) (a : ScaleAtom L) :
    slotPush (slotEquiv 1) ((D).GB.N₀ L a)=(D).GB.N₀ L a := by
  rcases a with (q|b)|j
  · exact clique_background q 1
  · exact spec_background_reflected hW b (spec A hW b) ((gramInputs A hW).protects b)
      ((prefixReference hW hMR hFour A).rp₀ (.inr b) reservedCut reservedCut_family)
  · exact tail_background (paperTail L j) 1

/-- The actual generic-background contribution on a block is the normalized
G-polarization law of the matching piece. It vanishes off the middle blocks. -/
noncomputable def genericPart (w : Target.Weil) (L : ℕ) : (a : ScaleAtom L)→AtomMeasure paperM0 blocks paperTail L a
  | .inl (.inr b) => match blockSite b with
    | .inl i => let f:=jointFrame b i (blockNonempty w b);f.P⁻¹ • f.Gpol
    | .inr _ => 0
  | .inl (.inl _) | .inr _ => 0

noncomputable def invariantPart (L : ℕ) (a : ScaleAtom L) : AtomMeasure paperM0 blocks paperTail L a :=
  (D).GB.N₀ L a-genericPart hW L a

theorem invariant_middle (L : ℕ) (b : Blk) (i : Fin 33) (h : blockSite b=.inl i) :
    let f:=jointFrame b i (blockNonempty hW b)
    invariantPart U H L (.inl (.inr b))=(D).R.law paperTail L (.inl (.inr b))+f.P⁻¹ • (f.Eadd+f.Hdiag) := by
  intro f
  have he:=physical_middle_gram_increment U H L b i h
  change (D).GB.N₀ L (.inl (.inr b))-(D).R.law paperTail L (.inl (.inr b))=f.P⁻¹ • (f.Eadd+f.Gpol+f.Hdiag) at he
  simp only [invariantPart,genericPart,h]
  have hi : (D).GB.N₀ L (.inl (.inr b))=f.P⁻¹ • (f.Eadd+f.Gpol+f.Hdiag)+(D).R.law paperTail L (.inl (.inr b)) :=
    (sub_eq_iff_eq_add).mp he
  rw [hi]
  simp only [smul_add]
  abel

private theorem matching_increment_moves (b : Blk) (i : Fin 33) (k : Fin 6) :
    let f:=jointFrame b i (blockNonempty hW b)
    slotPush (slotEquiv k) (f.P⁻¹ • (f.Eadd+f.Hdiag))=f.P⁻¹ • (f.Eadd+f.Hdiag) := by
  intro f
  have hE:=middleBlock_oneLayerExch (primes b) (blockNonempty hW b) ((root i).law (primes b) (blockNonempty hW b))
  have hi : ∀q,SlotInv (slotG q) (f.P⁻¹ • (f.Eadd+f.Hdiag)) := slotInv_slotG_of_slotR fun h hh=>
    ((Eadd_slotR_inv f hE h hh).add (Hdiag_slotR_inv f hE h hh)).smul _
  have hmap : ∀k : Fin 6,∃l : Fin 6, ∀v : Slot,slotEquiv k v=slotG l v := by decide +kernel
  obtain ⟨q,hq⟩:=hmap k
  apply LinearMap.ext
  intro F
  rw [slotPush_apply,show (slotEquiv k:Slot→Slot)=slotG q from funext hq]
  exact hi q F

theorem upper_gram_eq (L : ℕ) (b : Blk) (i) (hs : blockSite b=.inr i) :
    (D).GB.N₀ L (.inl (.inr b))=(D).R.law paperTail L (.inl (.inr b)) := by
  have aux (S : PaperBlockSpec blockMap b) (hu : Sarkozy.ComparisonLawPaper.specUpper S=true) (hp : specProtects S)
      (hμ : reservedCut.Positive (signedIntegral (S.toAtom hW).law.weight)) :
      (specGram hW firstInputs S hp hμ).N₀=signedIntegral (S.toAtom hW).law.weight := by
    cases S with
    | upper _=>rfl
    | middleUniform _ | middleIndividual _ | middleCoherent _=>exact Bool.noConfusion hu
  apply aux (spec A hW b) _ ((gramInputs A hW).protects b) ((prefixReference hW hMR hFour A).rp₀ (.inr b) reservedCut reservedCut_family)
  rw [spec_upper_record A hW b i hs]
  rfl

theorem invariant_moves (L : ℕ) (a : ScaleAtom L) (k : Fin 6) :
    slotPush (slotEquiv k) (invariantPart U H L a)=invariantPart U H L a := by
  rcases a with (q|b)|j
  · simp only [invariantPart,genericPart,sub_zero]
    exact clique_background q k
  · cases hs : blockSite b with
    | inl i =>
      rw [invariant_middle U H L b i hs]
      apply LinearMap.ext
      intro F
      have h₁:=congrArg (fun P : SlotMeasure (Label b)=>P F) (production_reference_moves U H L (.inl (.inr b)) k)
      have h₂:=congrArg (fun P : SlotMeasure (Label b)=>P F) (matching_increment_moves (hW:=hW) b i k)
      simp only [slotPush_apply,LinearMap.add_apply] at h₁ h₂ ⊢
      rw [h₁,h₂]
    | inr i =>
      have he:=upper_gram_eq U H L b i hs
      simpa only [invariantPart,genericPart,hs,sub_zero,he] using production_reference_moves U H L (.inl (.inr b)) k
  · simp only [invariantPart,genericPart,sub_zero]
    exact tail_background (paperTail L j) k

end Sarkozy.RecordInduction.Selected.Repair.MatchingStar
