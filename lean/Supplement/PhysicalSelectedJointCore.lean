module

public import Supplement.PhysicalSelectedJointCoreMoment
public import Supplement.PhysicalMiddleRefinement

/-! Identify the four raw mean records at every actual middle atom, including the
dependent cast of the chosen prefix atom and the two restrictions of the refinement. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair

open Finset Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.PartVRecords Sarkozy.Labellings Sarkozy.TheoremC
  Sarkozy.UpperComparison Sarkozy.Comparison Sarkozy.Structured Sarkozy.RecordExpansion
  Sarkozy.EnvelopeEnergiesPaper Sarkozy.MiddleComparison Sarkozy.SignedComponents
  Sarkozy.BlockFrame Sarkozy.BlockSpecPaper Sarkozy.FirstStagePaper Sarkozy.DensityUpgrade
  Sarkozy.MiddleRecords Sarkozy.CancellationSteps Sarkozy.MainAnchor Sarkozy.MiddleRefinement
  Sarkozy.ComparisonLawPaper Sarkozy.GramBracketPaper Sarkozy.RecordInduction.Production Sarkozy.EnvelopesPaper
  Sarkozy.BlockAnchor Sarkozy.MainTarget Sarkozy.RecordInduction.BlockClosing
open Sarkozy.TheoremCBlock.Structured (wrapInc envIncL envIncR)

private def CoreMoment {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] (K : SlotMeasure X) : Prop :=
  ∀ hv : 0 < totalVariation (lawDensity K), MixedLpBound (variationLaw _ hv) (72/params.densityExponent) 1

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}

private theorem spec_core_moment {b : Blk} (i : Fin 33)
    (S : PaperBlockSpec blockMap b) (hu : specUpper S = false)
    (hP : specProtects S) (hμ : reservedCut.Positive (signedIntegral (S.toAtom hW).law.weight))
    (hf : SpecSign S) (dL dR : ℝ) (gl : SpecGate dL S) (gr : SpecGate dR S) (left : Bool) :
    let κ := ChosenMiddle.prices i
    let SD := FoldSpec.toSpecDataM hW firstInputs MainFinal2.tPaper_nonneg MainFinal2.tPaper_le_one
      (firstInputs.bmin b) κ.sF κ.aF κ.ℓ κ.sE κ.aE S (selectedMiddleFolds hW S hu)
    ∀ sg : SpecSides hW firstInputs dL dR S SD,
    let r := blockRefinementOf hW firstInputs dL dR S SD hP hμ hu hf gl gr sg
    let K := ∑ j,(if left then r.kL j else r.kR j) • r.κK j
    CoreMoment K := by
  cases S with
  | upper _ => contradiction
  | middleUniform M | middleIndividual M | middleCoherent M =>
    intro κ SD sg r K
    apply physical_middle_core_moment b M.hne _ M.W M.I M.hr
    intro j
    split_ifs
    · exact r.kL_nonneg j
    · exact r.kR_nonneg j

private noncomputable abbrev AtRef (b : Blk) (a : PrefixAtom hW hMR hFour A (.inr b)) :=
  AtomRefinement ((gram hW hMR hFour A).N 0 (.inl (.inr b)))
    ((firstStagePaper blockMap decay (paperSelAt (paperAtomMap blockMap) decay)
      hW (spec A hW) (TailCorrCore.tailInputsCorr hW hMR hFour) firstInputs).lam 0 (.inl (.inr b))) a.Δ

private noncomputable def coreAt {b : Blk} (left : Bool) (a : PrefixAtom hW hMR hFour A (.inr b))
    (r : AtRef b a) := ∑ j,(if left then r.left j else r.right j) • r.diag j

private theorem cast_coreAt {b : Blk} (left : Bool) (a a' : PrefixAtom hW hMR hFour A (.inr b))
    (e : a = a') (r : {v : AtRef b a' // v.equalSideMass}) :
    coreAt left a (((congrArg (fun a₀ => {v : AtRef (hMR := hMR) (hFour := hFour) b a₀ // v.equalSideMass}) e).mpr r).val) =
      coreAt left a' r.val := by
  subst a'
  rfl

variable (U : UpperRecordInputs hW A) (S : MiddleSideInputs hW A ChosenMiddle.prices)
local notation "I" => U.toPrefix (hMR := hMR) (hFour := hFour) ChosenMiddle.prices
local notation "BR" => signedMiddleRefinements (hMR := hMR) (hFour := hFour) U S
local notation "G" => refinementOfMiddle I BR

private theorem coreAt_eq_selected (b : Blk) (i : Fin 33) (hs : blockSite b = .inl i) (left : Bool) :
    let r := ChosenMiddle.selectedRefinement (hMR := hMR) (hFour := hFour) S b i hs
    coreAt left ((I).toFamily.pre (.inr b)) (middleAtBlock I BR b) =
      ∑ j ∈ (@univ r.IK r.IKFintype),(if left then r.kL j else r.kR j) • r.κK j := by
  dsimp only
  have hm : (blockSite b).isLeft := by simp [hs]
  rw [middleAtBlock,dite_eq_left hm]
  have aux (s : Site) (hs' : blockSite b = s) (hl : s.isLeft) (he : s = .inl i) :
      (middleBracketAtSite (hMR := hMR) (hFour := hFour) U S b s hs' hl).val =
        (middleBracket U S b i hs).val := by
    cases s with
    | inl _ => cases Sum.inl.inj he; rfl
    | inr _ => contradiction
  rw [signedMiddleRefinements,aux _ rfl hm hs]
  let a := atomOf hW firstInputs (spec A hW b) (middleData ChosenMiddle.prices b i hs)
  let r := ChosenMiddle.selectedRefinement (hMR := hMR) (hFour := hFour) S b i hs
  let v : AtRef (hMR := hMR) (hFour := hFour) b a :=
    { repl := r.repl, K := r.IK, finiteK := r.IKFintype, left := r.kL, right := r.kR
      left_nonneg := r.kL_nonneg, right_nonneg := r.kR_nonneg
      diag := r.κK, positive := r.κK_pos, diagonal := r.κK_diag, bracket := r.bracket }
  have gl := middleSideGates (hW := hW) (A := A) b i hs (S.left i) (S.left_gate i)
  have gr := middleSideGates (hW := hW) (A := A) b i hs (S.right i) (S.right_gate i)
  have hμ := (prefixReference hW hMR hFour A).rp₀ (.inr b) reservedCut reservedCut_family
  have heq : v.equalSideMass := by
    intro sel
    exact blockRefinementOf_LR hW firstInputs (S.left i) (S.right i) sel (spec A hW b)
      (middleData ChosenMiddle.prices b i hs) ((gramInputs A hW).protects b) hμ
      gl.1 gl.2.1 gl.2.2 gr.2.2 (S.grams b i hs)
  have he := cast_coreAt (hMR := hMR) (hFour := hFour) left ((I).toFamily.pre (.inr b)) a
    (U.pre_middle ChosenMiddle.prices b i hs) ⟨v,heq⟩
  exact he

/-- Exact matching replacement increment at an atom of the actual twofold-restricted refinement. -/
noncomputable def jointCoreIncrement {I₀ : PrefixFamily hW hMR hFour A} (G₀ : Refinement I₀.toFamily)
    (left : Bool) (L : ℕ) (a : ScaleAtom L) :=
  let M := onOthers (prefixOnly G₀)
  ∑ j,(if left then M.kL L a j else M.kR L a j) • M.κK L a j

attribute [local irreducible] otherAtoms kept

/-- The core of the physical restricted refinement is the four-record sum of the
selected fold/matching bracket, with the same side coefficients at every scale. -/
theorem jointCoreIncrement_eq_selected (left : Bool) (L : ℕ) (b : Blk) (i : Fin 33) (hs : blockSite b = .inl i) :
    let r := ChosenMiddle.selectedRefinement (hMR := hMR) (hFour := hFour) S b i hs
    jointCoreIncrement G left L (.inl (.inr b)) =
      ∑ j ∈ (@univ r.IK r.IKFintype),(if left then r.kL j else r.kR j) • r.κK j := by
  let β : ScaleAtom L := .inl (.inr b)
  have hk : kept L β := kept_of_mem ((block_mem_other_iff L b).mpr (by simp [hs]))
  have he : jointCoreIncrement G left L β = coreAt left ((I).toFamily.pre (.inr b)) (middleAtBlock I BR b) := by
    simp only [jointCoreIncrement,onOthers,prefixOnly,EnvelopeRefinement.restrictAtoms,hk,β,Sum.isLeft_inl,↓reduceIte]
    rfl
  exact he.trans (coreAt_eq_selected U S b i hs left)

/-- Both selected native middle cores have the published unit moment without any
of the unreplaced norm envelopes. -/
theorem jointCoreIncrement_middle (left : Bool) (L : ℕ) (b : Blk) (i : Fin 33) (hs : blockSite b = .inl i)
    (hv : 0 < totalVariation (lawDensity (jointCoreIncrement G left L (.inl (.inr b))))) :
    MixedLpBound (variationLaw _ hv) (72/params.densityExponent) 1 := by
  have gl := middleSideGates (hW := hW) (A := A) b i hs (S.left i) (S.left_gate i)
  have gr := middleSideGates (hW := hW) (A := A) b i hs (S.right i) (S.right_gate i)
  have hμ := (prefixReference hW hMR hFour A).rp₀ (.inr b) reservedCut reservedCut_family
  have hm := spec_core_moment i (spec A hW b) gl.1
    ((gramInputs A hW).protects b) hμ gl.2.1 (S.left i) (S.right i) gl.2.2 gr.2.2 left (S.grams b i hs)
  have he := jointCoreIncrement_eq_selected (hMR := hMR) (hFour := hFour) U S left L b i hs
  exact (show CoreMoment (jointCoreIncrement G left L (.inl (.inr b))) from he.symm ▸ hm) hv

end Sarkozy.RecordInduction.Selected.Repair
