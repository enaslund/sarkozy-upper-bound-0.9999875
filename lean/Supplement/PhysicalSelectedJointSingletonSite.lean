module

public import Supplement.PhysicalSelectedJointSingleton

/-! Identify the singleton mean terms with the chosen piece's fold and matching
records through the actual prefix, Gram law and restricted refinement. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle

open Finset Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.PartVRecords Sarkozy.Labellings Sarkozy.TheoremC
  Sarkozy.MiddleComparison Sarkozy.SignedComponents Sarkozy.MiddleRefinement Sarkozy.RecordExpansion
  Sarkozy.BlockFrame Sarkozy.BlockSpecPaper Sarkozy.FirstStagePaper Sarkozy.MiddleRecords Sarkozy.SignedEstimates
  Sarkozy.CancellationSteps Sarkozy.MainAnchor Sarkozy.GramBracketPaper Sarkozy.ComparisonLawPaper
  Sarkozy.RecordInduction.BlockClosing Sarkozy.RecordInduction.Production

noncomputable abbrev physicalFolds (hW : Target.Weil) (b : Blk) :=
  paperComponents (paperMiddleEstimates hW b (blockNonempty hW b)).toDC

private def HasRoot {b : Blk} (ρ : FiniteLaw (ZMod 6 × Fin 2 → PartV.BlockLabel (primes b))) :
    PaperBlockSpec blockMap b → Prop
  | .upper _ => False
  | .middleUniform M => uniformRoot (primes b) M.hne = ρ
  | .middleIndividual M => individualBlockRoot (primes b) M.u M.hne.L2 = ρ
  | .middleCoherent M => coherentBlockRoot (primes b) M.D M.u M.hη M.hne.L2 = ρ

private theorem selected_hasRoot (A : LocalInputs) (hW : Target.Weil) (b : Blk) (i : Fin 33)
    (hs : blockSite b = .inl i) : HasRoot ((root i).law _ (blockNonempty hW b)) (spec A hW b) := by
  have hm (s : Root) (H : RootBounds b i (blockNonempty hW b) s) :
      HasRoot (s.law _ (blockNonempty hW b)) (middle A hW b i hs s H) := by cases s <;> rfl
  have aux (s : Site) (hv : blockSite b = s) (he : s = .inl i) :
      HasRoot ((root i).law _ (blockNonempty hW b)) (selectedSite A hW b s hv) := by
    cases s with
    | inl _ => cases Sum.inl.inj he; exact hm _ _
    | inr _ => contradiction
  exact aux _ rfl hs

private theorem frame_pin (w : Target.Weil) (b : Blk) (i : Fin 33) (hn : MiddleNonempty (primes b))
    (ρ : FiniteLaw (ZMod 6 × Fin 2 → PartV.BlockLabel (primes b))) (W : MiddleWeights)
    (I : MiddleInputs) {r : ℝ} (hr : 0 ≤ r) (hw : W = pieceWeights i) (hI : I = pieceInputs i)
    (hr' : r = 1/√(blockLeast b:ℝ)) (hρ : ρ = (root i).law _ hn) (left : Bool) :
    let F := middleFrame (primes b) hn ρ W I hr (firstInputs.bmin b) (classThree_blockPrimes b)
    let κ := prices i
    let R := (ofFoldM (primes b) (classThree_blockPrimes b) hn ρ W I hr (firstInputs.bmin b)
      (physicalFolds w b) MainFinal2.tPaper MainFinal2.tPaper_nonneg MainFinal2.tPaper_le_one (firstInputs.bmin b)
      κ.sF κ.aF κ.ℓ κ.sE κ.aE).toReplacements
    let D := jointFrame b i hn
    let S := jointReplacements b i hn (physicalFolds w b)
    let k := sideCoefL D S (side i) (side i)
    (∑ s : SideIdx,(if left then sideCoefL F R (side i) (side i) s else sideCoefR F R (side i) (side i) s) •
      sideRec F s) = (∑ s : SideIdx,k s • sideRec D s) ∧
      F.Nbr0 - signedIntegral (middleBlockReference (primes b) hn ρ W hr).weight =
        D.P⁻¹ • (D.Eadd+D.Gpol+D.Hdiag) := by
  subst W I r ρ
  intro F κ R D S k
  constructor
  · cases left <;> apply sum_congr rfl <;> intro s _ <;> rcases s with j|j <;> fin_cases j <;> rfl
  · rw [←middleFrame_mu _ hn _ (pieceWeights i) (pieceInputs i) hr (firstInputs.bmin b) (classThree_blockPrimes b)]
    exact D.Nbr0_sub_mu

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}

private theorem core_spec_pin {b : Blk} (i : Fin 33) (S : PaperBlockSpec blockMap b) (sh : ShapeAt i S)
    (hroot : HasRoot ((root i).law _ (blockNonempty hW b)) S) (hu : specUpper S=false) (hP : specProtects S)
    (hμ : reservedCut.Positive (signedIntegral (S.toAtom hW).law.weight)) (hf : SpecSign S) (g : SpecGate (side i) S)
    (left : Bool) :
    let hn := blockNonempty hW b
    let D := jointFrame b i hn
    let k := sideCoefL D (jointReplacements b i hn (physicalFolds hW b)) (side i) (side i)
    let κ := prices i
    let SD := FoldSpec.toSpecDataM hW firstInputs MainFinal2.tPaper_nonneg MainFinal2.tPaper_le_one
      (firstInputs.bmin b) κ.sF κ.aF κ.ℓ κ.sE κ.aE S (selectedMiddleFolds hW S hu)
    ∀ sg : SpecSides hW firstInputs (side i) (side i) S SD,
    let r := blockRefinementOf hW firstInputs (side i) (side i) S SD hP hμ hu hf g g sg
    (∑ j ∈ (@univ r.IK r.IKFintype),(if left then r.kL j else r.kR j) • r.κK j) =
      ∑ j : SideIdx,k j • sideRec D j := by
  cases S with
  | upper _ => contradiction
  | middleUniform M | middleIndividual M | middleCoherent M =>
    obtain ⟨hw,hI,hr⟩ := sh
    intro hn D k κ SD sg r
    exact (frame_pin hW b i M.hne _ M.W M.I M.hr hw hI (hr.trans (MainFinal.blockScale_eq_inv_sqrt b)) hroot left).1

private theorem gram_spec_pin {b : Blk} (i : Fin 33) (S : PaperBlockSpec blockMap b) (sh : ShapeAt i S)
    (hroot : HasRoot ((root i).law _ (blockNonempty hW b)) S) (hP : specProtects S)
    (hμ : reservedCut.Positive (signedIntegral (S.toAtom hW).law.weight)) :
    let D := jointFrame b i (blockNonempty hW b)
    (specGram hW firstInputs S hP hμ).N₀ - signedIntegral (S.toAtom hW).law.weight =
      D.P⁻¹ • (D.Eadd+D.Gpol+D.Hdiag) := by
  cases S with
  | upper _ => contradiction
  | middleUniform M | middleIndividual M | middleCoherent M =>
    obtain ⟨hw,hI,hr⟩ := sh
    intro D
    exact (frame_pin hW b i M.hne _ M.W M.I M.hr hw hI (hr.trans (MainFinal.blockScale_eq_inv_sqrt b)) hroot true).2

/-- The reserved Gram increment on a selected middle block is precisely the
three normalized frame records. This identity is independent of the side refinement. -/
theorem physical_middle_gram_increment (U : UpperRecordInputs hW A)
    {G : Refinement (U.toPrefix (hMR:=hMR) (hFour:=hFour) prices).toFamily}
    {d : LedgerInputs.Channel → ℝ}
    (H : ComplementBounds (I := (U.toPrefix (hMR:=hMR) (hFour:=hFour) prices).toFamily)
      (prefixOnly (I := U.toPrefix (hMR:=hMR) (hFour:=hFour) prices) G) d)
    (L : ℕ) (b : Blk) (i : Fin 33) (hs : blockSite b=.inl i) :
    let D := jointFrame b i (blockNonempty hW b)
    (productionData H).GB.N₀ L (.inl (.inr b)) - (productionData H).R.law paperTail L (.inl (.inr b)) =
      D.P⁻¹ • (D.Eadd+D.Gpol+D.Hdiag) := by
  let D := jointFrame b i (blockNonempty hW b)
  let a : ScaleAtom L := .inl (.inr b)
  have e : (productionData H).GB.N₀ L a - (productionData H).R.law paperTail L a = D.P⁻¹ • (D.Eadd+D.Gpol+D.Hdiag) :=
    gram_spec_pin i (spec A hW b) (selected_shape A hW b i hs) (selected_hasRoot A hW b i hs)
      ((gramInputs A hW).protects b) ((prefixReference hW hMR hFour A).rp₀ (.inr b) reservedCut reservedCut_family)
  exact e

variable (U : UpperRecordInputs hW A) (g : FoldGrams hW A)
local notation "S₀" => sideInputs hW A g
local notation "I₀" => U.toPrefix (hMR := hMR) (hFour := hFour) prices
local notation "G₀" => refinementOfMiddle I₀ (signedMiddleRefinements (hMR := hMR) (hFour := hFour) U S₀)
variable {d : LedgerInputs.Channel → ℝ} (H : ComplementBounds (prefixOnly (refinementOfMiddle
  (U.toPrefix (hMR := hMR) (hFour := hFour) prices)
  (signedMiddleRefinements (hMR := hMR) (hFour := hFour) U (sideInputs hW A g)))) d)

/-- On the true selected refinement a singleton mean increment contains exactly the
restorable contribution and the remaining physical H filling record. -/
theorem retainedSiteIncrement_middle (left : Bool) (L : ℕ) (b : Blk) (i : Fin 33) (hs : blockSite b = .inl i) :
    let hn := blockNonempty hW b
    let D := jointFrame b i hn
    retainedSiteIncrement H left L (.inl (.inr b)) =
      oneBlockIncrement b i hn (physicalFolds hW b) + D.P⁻¹ • D.Hdiag := by
  intro hn D
  let β : ScaleAtom L := .inl (.inr b)
  let k := sideCoefL D (jointReplacements b i hn (physicalFolds hW b)) (side i) (side i)
  have hμ := (prefixReference hW hMR hFour A).rp₀ (.inr b) reservedCut reservedCut_family
  have hp := (gramInputs A hW).protects b
  have sh := selected_shape A hW b i hs
  have hr := selected_hasRoot A hW b i hs
  have gates := middleSideGates (hW := hW) (A := A) b i hs (side i) (side_nonneg i)
  have hG : (productionData H).GB.N₀ L β - (productionData H).R.law paperTail L β = D.P⁻¹ • (D.Eadd+D.Gpol+D.Hdiag) :=
    gram_spec_pin i (spec A hW b) sh hr hp hμ
  have hK : retainedMeanIncrement H left L β = ∑ s : SideIdx,k s • sideRec D s := by
    have hj : jointSite β = some true := by simp [β,jointSite,hs]
    rw [retainedMeanIncrement,hj]
    change jointCoreIncrement G₀ left L β = _
    rw [jointCoreIncrement_eq_selected (hMR := hMR) (hFour := hFour) U S₀ left L b i hs]
    exact core_spec_pin i (spec A hW b) sh hr gates.1 hp hμ gates.2.1 gates.2.2 left (g b i hs)
  change ((productionData H).GB.N₀ L β - (productionData H).R.law paperTail L β) + retainedMeanIncrement H left L β =
    (D.P⁻¹ • (D.Eadd+D.Gpol) + ∑ s : SideIdx,k s • sideRec D s) + D.P⁻¹ • D.Hdiag
  rw [hG,hK,smul_add]
  abel

end Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle
