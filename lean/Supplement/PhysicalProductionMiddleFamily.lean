module

public import Supplement.PhysicalProductionMiddleFrame
public import Supplement.PhysicalProductionTermEnergy

/-! Mixed moments of signed middle comparison increments at their physical specification. -/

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

private def MiddleMoment {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] (K : SlotMeasure X) : Prop :=
  ∀ hv : 0 < totalVariation (lawDensity K), MixedLpBound (variationLaw _ hv) (72/params.densityExponent) 1

private noncomputable def indexedMiddleMeasure {X T J : Type} [Fintype X] [DecidableEq X] [Fintype T]
    [DecidableEq T] [Fintype J] (op : Option Bool) (π : T → ChangeType → ℝ)
    (D : T → ChangeType → SlotMeasure X) (repl : Finset T) (l r : J → ℝ) (diag : J → SlotMeasure X) :
    SlotMeasure X := match op with
  | none => ∑ t, (π t .sym • D t .sym + π t .skew • D t .skew)
  | some left => (∑ j, (if left then l j else r j) • diag j) +
      ∑ t, if t ∈ repl then 0 else π t .sym • D t .sym + π t .skew • D t .skew

private theorem frame_change_moment (b : Blk) (i : Fin 33) (hs : blockSite b = .inl i)
    (hne : MiddleNonempty (primes b)) (root : FiniteLaw (ZMod 6 × Fin 2 → PartV.BlockLabel (primes b)))
    (W : MiddleWeights) (I : MiddleInputs) {r : ℝ} (hr : 0 ≤ r)
    (C : FoldComponents (primes b) hne)
    (hw : W = pieceWeights i) (hI : I = pieceInputs i) (hscale : r = 1/Real.sqrt (blockLeast b:ℝ))
    (dL dR : ℝ) (hl : 0 ≤ W.w .D*dL-W.v .D) (hR : 0 ≤ W.w .D*dR-W.v .D) (op : Option Bool) :
    let κ := ChosenMiddle.prices i
    let F := middleFrame (primes b) hne root W I hr (firstInputs.bmin b) (classThree_blockPrimes b)
    let R := (ofFoldM (primes b) (classThree_blockPrimes b) hne root W I hr (firstInputs.bmin b)
      C MainFinal2.tPaper MainFinal2.tPaper_nonneg MainFinal2.tPaper_le_one
      (firstInputs.bmin b) κ.sF κ.aF κ.ℓ κ.sE κ.aE).toReplacements
    let K := indexedMiddleMeasure op R.piT (fun t _ => envT F t) replSet
      (sideCoefL F R dL dR) (sideCoefR F R dL dR) (sideRec F)
    MiddleMoment K := by
  intro κ F R K
  have H := physical_middle_measure_moment b i hs hne root W I hr C hw hI hscale
  cases op with
  | none =>
    change MiddleMoment (middleWrapMeasure R)
    rw [middle_wrap_eq R]
    exact H false _ fun _ => add_nonneg (R.piT_nonneg _ _) (R.piT_nonneg _ _)
  | some left =>
    cases left
    · change MiddleMoment (middleSideMeasure R (sideCoefR F R dL dR))
      rw [middle_side_eq R _ (fun _ => rfl)]
      exact H true _ fun j => sideCoefR_nonneg F R hl hR (.inl j)
    · change MiddleMoment (middleSideMeasure R (sideCoefL F R dL dR))
      rw [middle_side_eq R _ (fun _ => rfl)]
      exact H true _ fun j => sideCoefL_nonneg F R hl hR (.inl j)

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}

private theorem spec_change_moment {b : Blk} {i : Fin 33} (hs : blockSite b = .inl i)
    (S : PaperBlockSpec blockMap b) (sh : ChosenMiddle.ShapeAt i S) (hu : specUpper S = false)
    (hP : specProtects S) (hμ : reservedCut.Positive (signedIntegral (S.toAtom hW).law.weight))
    (hf : SpecSign S) (dL dR : ℝ) (gl : SpecGate dL S) (gr : SpecGate dR S) (op : Option Bool) :
    let κ := ChosenMiddle.prices i
    let SD := FoldSpec.toSpecDataM hW firstInputs MainFinal2.tPaper_nonneg MainFinal2.tPaper_le_one
      (firstInputs.bmin b) κ.sF κ.aF κ.ℓ κ.sE κ.aE S (selectedMiddleFolds hW S hu)
    ∀ sg : SpecSides hW firstInputs dL dR S SD,
    let r := blockRefinementOf hW firstInputs dL dR S SD hP hμ hu hf gl gr sg
    let a := atomOf hW firstInputs S SD
    let K := indexedMiddleMeasure op a.πt a.D r.repl r.kL r.kR r.κK
    MiddleMoment K := by
  cases S with
  | upper _ => contradiction
  | middleUniform M | middleIndividual M | middleCoherent M =>
    obtain ⟨hw,hI,hr⟩ := sh
    intro κ SD sg r a K
    exact frame_change_moment b i hs M.hne _ M.W M.I M.hr _ hw hI (hr.trans (MainFinal.blockScale_eq_inv_sqrt b))
      dL dR gl gr op

private noncomputable abbrev AtRef (b : Blk) (a : PrefixAtom hW hMR hFour A (.inr b)) :=
  AtomRefinement ((gram hW hMR hFour A).N 0 (.inl (.inr b)))
    ((firstStagePaper blockMap decay (paperSelAt (paperAtomMap blockMap) decay)
      hW (spec A hW) (TailCorrCore.tailInputsCorr hW hMR hFour) firstInputs).lam 0 (.inl (.inr b))) a.Δ

private noncomputable def atMeasure {b : Blk} (op : Option Bool) (a : PrefixAtom hW hMR hFour A (.inr b))
    (r : AtRef b a) := indexedMiddleMeasure op a.πt a.D r.repl r.left r.right r.diag

private theorem cast_atMeasure {b : Blk} (op : Option Bool) (a a' : PrefixAtom hW hMR hFour A (.inr b))
    (e : a = a') (r : {v : AtRef b a' // v.equalSideMass}) :
    atMeasure op a (((congrArg (fun a₀ => {v : AtRef (hMR := hMR) (hFour := hFour) b a₀ // v.equalSideMass}) e).mpr r).val) =
      atMeasure op a' r.val := by
  subst a'
  rfl

variable (U : UpperRecordInputs hW A) (S : MiddleSideInputs hW A ChosenMiddle.prices)
local notation "I" => U.toPrefix (hMR := hMR) (hFour := hFour) ChosenMiddle.prices
local notation "BR" => signedMiddleRefinements (hMR := hMR) (hFour := hFour) U S
local notation "G" => refinementOfMiddle I BR

private theorem atMeasure_moment (b : Blk) (i : Fin 33) (hs : blockSite b = .inl i) (op : Option Bool) :
    MiddleMoment (atMeasure op ((I).toFamily.pre (.inr b)) (middleAtBlock I BR b)) := by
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
  have he := cast_atMeasure (hMR := hMR) (hFour := hFour) op ((I).toFamily.pre (.inr b)) a
    (U.pre_middle ChosenMiddle.prices b i hs) ⟨v,heq⟩
  rw [show atMeasure op ((I).toFamily.pre (.inr b)) (middleBracket U S b i hs).val = atMeasure op a v from he]
  exact spec_change_moment hs (spec A hW b) (ChosenMiddle.selected_shape A hW b i hs) gl.1
    ((gramInputs A hW).protects b) hμ gl.2.1 (S.left i) (S.right i) gl.2.2 gr.2.2 op (S.grams b i hs)

variable {d : LedgerInputs.Channel → ℝ}

attribute [local irreducible] otherAtoms kept

private theorem if_smul_sum {M : Type} [AddCommMonoid M] [Module ℝ M] (p : Prop) {dl dr de : Decidable p}
    (a b : ℝ) (A B : M) :
    (@ite ℝ p dl 0 a) • A + (@ite ℝ p dr 0 b) • B = @ite M p de 0 (a • A + b • B) := by
  by_cases h : p <;> simp [h]

private theorem native_middle_forms {I₀ : PrefixFamily hW hMR hFour A} (R₀ : MiddleRefinements I₀)
    (H₀ : ComplementBounds (prefixOnly (refinementOfMiddle I₀ R₀)) d) (L : ℕ) (b : Blk) (i : Fin 33) (hs : blockSite b = .inl i) :
    let a := I₀.toFamily.pre (.inr b)
    let r := middleAtBlock I₀ R₀ b
    wrapInc (productionData H₀) L (.inl (.inr b)) = atMeasure none a r ∧
      envIncL (productionData H₀) L (.inl (.inr b)) = atMeasure (some true) a r ∧
      envIncR (productionData H₀) L (.inl (.inr b)) = atMeasure (some false) a r := by
  intro a r
  classical
  let M := onOthers (prefixOnly (refinementOfMiddle I₀ R₀))
  let β : ScaleAtom L := .inl (.inr b)
  have hk : kept L β := kept_of_mem ((block_mem_other_iff L b).mpr (by simp [hs]))
  have hr : M.repl L β = r.repl := by
    simp only [M,onOthers,prefixOnly,EnvelopeRefinement.restrictAtoms,hk,β,Sum.isLeft_inl,↓reduceIte]
    rfl
  have hl (j : M.IK L β) : M.kL L β j = r.left j := by
    simp only [M,onOthers,prefixOnly,EnvelopeRefinement.restrictAtoms,hk,β,Sum.isLeft_inl,↓reduceIte]
    rfl
  have hR (j : M.IK L β) : M.kR L β j = r.right j := by
    simp only [M,onOthers,prefixOnly,EnvelopeRefinement.restrictAtoms,hk,β,Sum.isLeft_inl,↓reduceIte]
    rfl
  have he : M.extra L β = ∑ t : a.T, if t ∈ r.repl then 0 else
      a.πt t .sym • a.D t .sym + a.πt t .skew • a.D t .skew := by
    unfold EnvelopeRefinement.extra
    apply sum_congr rfl
    intro t _
    change (∑ e, (if t ∈ M.repl L β then 0 else a.πt t e) • a.D t e) = _
    rw [hr,sum_changeType]
    exact if_smul_sum (t ∈ r.repl) (a.πt t .sym) (a.πt t .skew) (a.D t .sym) (a.D t .skew)
  refine ⟨rfl,?_,?_⟩
  · change (∑ j, M.coefL L β j • M.recd L β j) = _
    rw [M.sum_coefL_smul,he]
    simp_rw [hl]
    dsimp only [atMeasure,indexedMiddleMeasure,ite_true]
    refine congrArg₂ (· + ·) rfl (sum_congr rfl fun t _ => ?_)
    exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
  · change (∑ j, M.coefR L β j • M.recd L β j) = _
    rw [M.sum_coefR_smul,he]
    simp_rw [hR]
    dsimp only [atMeasure,indexedMiddleMeasure,Bool.false_eq_true,ite_false]
    refine congrArg₂ (· + ·) rfl (sum_congr rfl fun t _ => ?_)
    exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

/-- The actual three increments of the assembled signed middle refinement have unit mixed
moment at the published density exponent on every physical middle block. -/
theorem production_middle_moments (H : ComplementBounds (prefixOnly (refinementOfMiddle (U.toPrefix (hMR := hMR)
    (hFour := hFour) ChosenMiddle.prices) (signedMiddleRefinements (hMR := hMR) (hFour := hFour) U S))) d) (L : ℕ) (b : Blk) (i : Fin 33) (hs : blockSite b = .inl i)
    (K : SlotMeasure (PartV.BlockLabel (primes b))) (hK : productionChangeAt H L (.inl (.inr b)) K)
    (hv : 0 < totalVariation (lawDensity K)) :
    MixedLpBound (variationLaw _ hv) (72/params.densityExponent) 1 := by
  obtain ⟨hW,hL,hR⟩ := native_middle_forms BR H L b i hs
  unfold productionChangeAt at hK
  rw [hW,hL,hR] at hK
  rcases hK with rfl|rfl|rfl
  · exact atMeasure_moment U S b i hs none hv
  · exact atMeasure_moment U S b i hs (some true) hv
  · exact atMeasure_moment U S b i hs (some false) hv

end Sarkozy.RecordInduction.Selected.Repair
