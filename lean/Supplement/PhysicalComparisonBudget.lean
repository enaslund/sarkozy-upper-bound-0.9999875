module

public import Supplement.PhysicalComparisonFrame
public import Supplement.PhysicalMatchingBudget

/-! The published comparison budgets from the sharp symmetric and skew
fold norms on the selected middle blocks. -/

@[expose] public section

namespace Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle

open Finset Sarkozy.TheoremC Sarkozy.BlockFrame Sarkozy.PartVLaws Sarkozy.PartV
  Sarkozy.MiddleRefinement Sarkozy.PartVRecords Sarkozy.RecordExpansion Sarkozy.BlockSpecPaper
  Sarkozy.FirstStagePaper Sarkozy.CancellationSteps Sarkozy.BlockAnchor Sarkozy.MainAnchor
  Sarkozy.MainTarget Sarkozy.EnvelopesPaper Sarkozy.RecordInduction.BlockClosing
  Sarkozy.MiddleComparison Sarkozy.ComparisonLawPaper Sarkozy.MainFinal Sarkozy.GramBracketPaper
  Sarkozy.MiddleRecords Sarkozy.SignedComponents

private noncomputable def majorant (e : ChangeType) (b : Blk) (i : Fin 33) : ℝ :=
  ((second e i:ℝ)*BlockSpecPaper.blockScale b^2 + (third e i:ℝ)*BlockSpecPaper.blockScale b^3)*
    (StageCharges.normalizer b*UpperPrice.selection b)

private theorem frame_budget {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    {acc : X → X → Prop} {E : Type} {Q : Queries E} {b : Blk} {i : Fin 33}
    (hs : blockSite b = .inl i) (hb : pieceStart i ≤ blockLeast b)
    (D : FrameData X) (R : Replacements D acc Q) (hF : FrameFacts D acc Q)
    (hw : D.W = pieceWeights i) (hI : D.I = pieceInputs i) (hr : D.r = BlockSpecPaper.blockScale b)
    (hf : FoldSizes R.N D.r (prices i)) (hn : NonfoldSizes R.N
      (blockLeast b) D.r (comparisonSymE i) (prices i).aE) :
    (R.toAtom hF).sprice (UpperPrice.selection b) ≤ majorant .sym b i ∧
      (R.toAtom hF).aprice (UpperPrice.selection b) ≤ majorant .skew b i := by
  have hb' : (pieceStart i:ℝ) ≤ blockLeast b := by exact_mod_cast hb
  have hsel : 0 ≤ UpperPrice.selection b := selection_nonneg 0 (.inl (.inr b))
  have hfh : 0 ≤ D.I.f₁ + D.I.h₁ := by
    rw [hI]
    exact add_nonneg (pieceInputs_nonneg i).2.2.1 (pieceInputs_nonneg i).2.2.2.2.1
  have H := component_frame_price D R hF i hb' (hr.trans (blockScale_eq_inv_sqrt b)) hsel hfh hf hn
  have next (e : ChangeType) : componentPolynomial e D.W D.I i D.r*(D.P⁻¹*UpperPrice.selection b) ≤
      majorant e b i := by
    have hP : 0 ≤ D.P⁻¹ * UpperPrice.selection b :=
      mul_nonneg (inv_nonneg.mpr (zero_le_one.trans (one_le_midPoly D.W D.r_nonneg))) hsel
    have hN : D.P⁻¹ = StageCharges.normalizer b := by
      simp only [FrameData.P,hw,hr,StageCharges.normalizer,hs]
    rw [hw,hI,hr,hN]
    rw [hN] at hP
    exact mul_le_mul_of_nonneg_right (component_polynomial_le e b i hb') hP
  exact ⟨H.1.trans (next .sym), H.2.trans (next .skew)⟩

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}

private theorem bounds_at_spec {b : Blk} {i : Fin 33} (hs : blockSite b = .inl i)
    (hb : pieceStart i ≤ blockLeast b) (S : PaperBlockSpec blockMap b) (sh : ShapeAt i S)
    (hu : specUpper S = false) :
    let κ := prices i
    let SD := FoldSpec.toSpecDataM hW firstInputs MainFinal2.tPaper_nonneg MainFinal2.tPaper_le_one
      (firstInputs.bmin b) κ.sF κ.aF κ.ℓ κ.sE κ.aE S (selectedMiddleFolds hW S hu)
    let a := atomOf hW firstInputs S SD
    foldAtData hW κ S SD → a.sprice (UpperPrice.selection b) ≤ majorant .sym b i ∧
      a.aprice (UpperPrice.selection b) ≤ majorant .skew b i := by
  cases S with
  | upper _ => exact False.elim sh
  | middleUniform M | middleIndividual M | middleCoherent M =>
    obtain ⟨hw,hI,hr⟩ := sh
    intro κ SD a hf
    first
    | apply frame_budget hs hb (frameU firstInputs M) SD.down.toReplacements (factsU firstInputs M) hw hI hr hf
    | apply frame_budget hs hb (frameI firstInputs M) SD.down.toReplacements (factsI firstInputs M) hw hI hr hf
    | apply frame_budget hs hb (frameC firstInputs M) SD.down.toReplacements (factsC firstInputs M) hw hI hr hf
    exact comparison_nonfold i hb M.hne _ M.W M.I M.hr (hr.trans (blockScale_eq_inv_sqrt b)) _

variable (U : UpperRecordInputs hW A)
local notation "I" => (U.toPrefix (hMR := hMR) (hFour := hFour) prices)

/-- The two scalar comparison budgets follow from the two fold norm
inequalities at each selected physical block. All other record ceilings,
the finite sums and the tail reserves are theorems. -/
theorem comparisonBudgets_of_fold (H : StagePrice.AnchorCharges) (F : ComparisonFoldBounds hW A) :
    ComparisonBudgets (hMR := hMR) (hFour := hFour) U := by
  have B (b : Blk) (i : Fin 33) (hs : blockSite b = .inl i) :
      (I).toFamily.symPrice b ≤ majorant .sym b i ∧ (I).toFamily.skewPrice b ≤ majorant .skew b i := by
    have hb : pieceStart i ≤ blockLeast b := by
      obtain ⟨j,hj⟩ := blockLeast_mem b
      rw [← hj]
      exact (blockPrimes_mem_piece hs j).1
    rw [Family.symPrice, Family.skewPrice, U.pre_middle prices b i hs]
    exact bounds_at_spec hs hb (spec A hW b) (selected_shape A hW b i hs)
      (middleSite_notUpper (hW := hW) (A := A) b i hs) (F b i hs)
  have sym := comparison_middle_le H .sym (f := (I).toFamily.symPrice) (fun b i hs => (B b i hs).1)
  have skew := comparison_middle_le H .skew (f := (I).toFamily.skewPrice) (fun b i hs => (B b i hs).2)
  constructor
  · apply (add_le_add (add_le_add le_rfl sym) le_rfl).trans
    have q := Rat.cast_le (K := ℝ) |>.mpr (show 12/2^70 + priceCeiling .sym +
      2^103/2^253 ≤ (LedgerInputs.limits .sym).hi by decide +kernel)
    simpa only [MainFinalF1c.tailStTC, MainFinalF1c.kSTC, Rat.cast_add, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] using q
  · apply (add_le_add (add_le_add le_rfl skew) le_rfl).trans
    have q := Rat.cast_le (K := ℝ) |>.mpr (show 12/2^70 + priceCeiling .skew +
      2^102/2^253 ≤ (LedgerInputs.limits .skew).hi by decide +kernel)
    simpa only [MainFinalF1c.tailAtTC, MainFinalF1c.kATC, Rat.cast_add, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] using q

end Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle
