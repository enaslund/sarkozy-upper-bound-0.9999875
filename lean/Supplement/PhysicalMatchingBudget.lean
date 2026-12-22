module

public import Supplement.PhysicalMatchingBlock
public import Supplement.PhysicalMatchingNorms
public import Supplement.PhysicalMatchingPolynomial

/-! The selected matching channel of the published ledger. The two signed
sides of a middle block have equal total price. Their common budget follows
from the physical nonfold norm estimates and the two anchor charges. -/

@[expose] public section

namespace Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle

open Finset Sarkozy.TheoremC Sarkozy.BlockFrame Sarkozy.PartVLaws Sarkozy.PartV
  Sarkozy.MiddleRefinement Sarkozy.UpperComparison Sarkozy.PartVRecords
  Sarkozy.RecordExpansion Sarkozy.BlockSpecPaper Sarkozy.FirstStagePaper
  Sarkozy.CancellationSteps Sarkozy.BlockAnchor Sarkozy.MainAnchor Sarkozy.MainTarget
  Sarkozy.EnvelopesPaper Sarkozy.RecordInduction.BlockClosing Sarkozy.MiddleComparison
  Sarkozy.ComparisonLawPaper Sarkozy.MainFinal Sarkozy.GramBracketPaper Sarkozy.MiddleRecords
  Sarkozy.SignedComponents
open CompletionData

def ShapeAt {b : Blk} (i : Fin 33) : PaperBlockSpec blockMap b → Prop
  | .upper _ => False
  | .middleUniform M => M.W = pieceWeights i ∧ M.I = pieceInputs i ∧ M.r = BlockSpecPaper.blockScale b
  | .middleIndividual M => M.W = pieceWeights i ∧ M.I = pieceInputs i ∧ M.r = BlockSpecPaper.blockScale b
  | .middleCoherent M => M.W = pieceWeights i ∧ M.I = pieceInputs i ∧ M.r = BlockSpecPaper.blockScale b

theorem selected_shape (A : LocalInputs) (hW : Target.Weil) (b : Blk) (i : Fin 33)
    (hs : blockSite b = .inl i) : ShapeAt i (spec A hW b) := by
  have hm (s : Root) (H : RootBounds b i (blockNonempty hW b) s) :
      ShapeAt i (middle A hW b i hs s H) := by cases s <;> exact ⟨rfl,rfl,rfl⟩
  have aux (s : Site) (hv : blockSite b = s) (he : s = .inl i) :
      ShapeAt i (selectedSite A hW b s hv) := by
    cases s with
    | inl _ => cases Sum.inl.inj he; exact hm _ _
    | inr _ => contradiction
  exact aux _ rfl hs

private theorem frame_bound {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    {acc : X → X → Prop} {E : Type} {Q : Queries E} {b : Blk} {i : Fin 33}
    (hs : blockSite b = .inl i) (hb : (pieceStart i:ℝ) ≤ blockLeast b)
    (D : FrameData X) (R : Replacements D acc Q) (hF : FrameFacts D acc Q)
    (hw : D.W = pieceWeights i) (hI : D.I = pieceInputs i) (hr : D.r = BlockSpecPaper.blockScale b)
    (hn : NonfoldSizes R.N (blockLeast b) D.r (HsumProof.kSE i) (prices i).aE) :
    (∑ t ∈ univ \ replSet, (R.piT t .sym+R.piT t .skew)*UpperPrice.selection b) +
      ∑ j, sideCoefL D R (side i) (side i) j * mass (sideRec D j) * UpperPrice.selection b ≤
    ((matchTwo i:ℝ)*BlockSpecPaper.blockScale b^2 + (matchThree i:ℝ)*BlockSpecPaper.blockScale b^3)*
      UpperPrice.selection b +
      (foldTwo i:ℝ)*BlockSpecPaper.blockScale b^2*(StageCharges.normalizer b*UpperPrice.selection b) := by
  have hsel : 0 ≤ UpperPrice.selection b := selection_nonneg 0 (.inl (.inr b))
  have hX : 4 ≤ pieceStart i := (by decide : 4 ≤ PartV.Q3).trans (pieceStart_ge_Q3 i)
  have hfh : 0 ≤ D.I.f₁ + D.I.h₁ := by
    rw [hI]; exact add_nonneg (pieceInputs_nonneg i).2.2.1 (pieceInputs_nonneg i).2.2.2.2.1
  obtain ⟨hEs,hEa,hM,hCs,hCa⟩ := hn
  have H := noFold_le D R hF hX hb (hr.trans (blockScale_eq_inv_sqrt b)) hsel hfh hEs hEa hM hCs hCa
  change _ ≤ MainFinal.midPoly D.W D.I (noFoldConsts (matchingPrices i)) (pieceStart i) (blockLeast b) *
      UpperPrice.selection b at H
  rw [hw,hI] at H
  rw [others_add_sideL R hF]
  refine add_le_add (H.trans (mul_le_mul_of_nonneg_right (nonfold_polynomial b i hb) hsel)) ?_
  apply le_of_eq
  simp only [FrameData.P, kSide, hr, hw, StageCharges.normalizer, hs]
  change _ = ((2*((record i).wD*value (rows i).side-(record i).vD):ℚ):ℝ) * _ * _
  push_cast
  change (PartV.midPoly (pieceWeights i) (BlockSpecPaper.blockScale b))⁻¹ * _ *
    (((record i).wD:ℝ)*(value (rows i).side:ℝ) - ((record i).vD:ℝ) +
     (((record i).wD:ℝ)*(value (rows i).side:ℝ) - ((record i).vD:ℝ))) * _ = _
  ring

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}

private theorem spec_bound {b : Blk} {i : Fin 33} (hs : blockSite b = .inl i)
    (hb : pieceStart i ≤ blockLeast b) (S : PaperBlockSpec blockMap b) (sh : ShapeAt i S)
    (hu : specUpper S = false) (hP : specProtects S)
    (hμ : reservedCut.Positive (signedIntegral (S.toAtom hW).law.weight)) (hf : SpecSign S)
    (g : SpecGate (side i) S) :
    let κ := prices i
    let SD := FoldSpec.toSpecDataM hW firstInputs MainFinal2.tPaper_nonneg MainFinal2.tPaper_le_one
      (firstInputs.bmin b) κ.sF κ.aF κ.ℓ κ.sE κ.aE S (selectedMiddleFolds hW S hu)
    ∀ G : SpecSides hW firstInputs (side i) (side i) S SD,
    let r := blockRefinementOf hW firstInputs (side i) (side i) S SD hP hμ hu hf g g G
    let a := atomOf hW firstInputs S SD
    (∑ t ∈ univ \ r.repl, (a.πt t .sym + a.πt t .skew)*UpperPrice.selection b) +
        ∑ k ∈ (@univ r.IK r.IKFintype), r.kL k*mass (r.κK k)*UpperPrice.selection b ≤
      ((matchTwo i:ℝ)*BlockSpecPaper.blockScale b^2 + (matchThree i:ℝ)*BlockSpecPaper.blockScale b^3)*
        UpperPrice.selection b +
        (foldTwo i:ℝ)*BlockSpecPaper.blockScale b^2*(StageCharges.normalizer b*UpperPrice.selection b) := by
  cases S with
  | upper _ => exact False.elim sh
  | middleUniform M | middleIndividual M | middleCoherent M =>
    obtain ⟨hw,hI,hr⟩ := sh
    intro κ SD G r a
    first
    | apply frame_bound hs (by exact_mod_cast hb) (frameU firstInputs M) SD.down.toReplacements
        (factsU firstInputs M) hw hI hr
    | apply frame_bound hs (by exact_mod_cast hb) (frameI firstInputs M) SD.down.toReplacements
        (factsI firstInputs M) hw hI hr
    | apply frame_bound hs (by exact_mod_cast hb) (frameC firstInputs M) SD.down.toReplacements
        (factsC firstInputs M) hw hI hr
    exact selected_nonfold i hb M.hne _ M.W M.I M.hr (hr.trans (blockScale_eq_inv_sqrt b)) _

variable (U : UpperRecordInputs hW A) (g : FoldGrams hW A)
local notation "S" => sideInputs hW A g
local notation "I" => (U.toPrefix (hMR := hMR) (hFour := hFour) prices)
local notation "R" => (signedMiddleRefinements (hMR := hMR) (hFour := hFour) U S)
local notation "G" => (refinementOfMiddle I R)

/-- No physical per-block price estimate is an input. -/
theorem matching_block_bound :
    MatchingBlockBound (fun b => (G).priceL 0 (.inl (.inr b))) := by
  intro b i hs
  change (G).priceL 0 (.inl (.inr b)) ≤ _
  rw [selected_price_eq (hMR := hMR) (hFour := hFour) U S b i hs]
  have hb : pieceStart i ≤ blockLeast b := by
    obtain ⟨j,hj⟩ := blockLeast_mem b
    rw [← hj]
    exact (blockPrimes_mem_piece hs j).1
  obtain ⟨hu,hf,hgate⟩ := middleSideGates (hW := hW) (A := A) b i hs (side i) (side_nonneg i)
  exact spec_bound hs hb (spec A hW b) (selected_shape A hW b i hs) hu ((gramInputs A hW).protects b)
    ((prefixReference hW hMR hFour A).rp₀ (.inr b) reservedCut reservedCut_family) hf hgate (g b i hs)

/-- Both signed sides fit the matching ledger using the two anchor histograms. -/
theorem signed_matching_budget (H : StagePrice.AnchorCharges) :
    (12/2^70 + middleBlockSum (fun b => (G).priceL 0 (.inl (.inr b)))) +
      (MainFinalF1c.tailStTC + MainFinalF1c.tailAtTC) ≤ ((LedgerInputs.limits .matching).hi:ℝ) :=
  matching_budget H (matching_block_bound U g)

/-- The two comparison budgets remaining after the physical matching estimate. -/
structure ComparisonBudgets : Prop where
  sym : (12/2^70 + middleBlockSum (I).toFamily.symPrice) + MainFinalF1c.tailStTC ≤
    ((LedgerInputs.limits .sym).hi:ℝ)
  skew : (12 / 2 ^ 70 + middleBlockSum (I).toFamily.skewPrice) + MainFinalF1c.tailAtTC ≤ ((LedgerInputs.limits .skew).hi:ℝ)

theorem ComparisonBudgets.toSignedMiddleBudgets (H : StagePrice.AnchorCharges)
    (C : ComparisonBudgets (hMR := hMR) (hFour := hFour) U) :
    SignedMiddleBudgets (hMR := hMR) (hFour := hFour) U S (fun k => ((LedgerInputs.limits k).hi:ℝ)) :=
  ⟨C.sym, C.skew, signed_matching_budget U g H⟩

end Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle
