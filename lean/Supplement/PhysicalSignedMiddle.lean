module

public import Supplement.PhysicalMiddleRefinement
public import Sarkozy.MiddleRefinement.Spec
public import Sarkozy.SignedComponents.Priced
public import Sarkozy.SignedEstimates.Paper

/-! Construct the selected middle comparison from the signed fold components
at 127/500 and the matching, merge and constant replacements. The only
refined matching bracket needed is the signed-side Gram on the two folds.
The two exchanged fold diagonals have equal total price. -/

@[expose] public section

open Finset

namespace Sarkozy.RecordInduction.Selected.Repair

open Sarkozy.TheoremC Sarkozy.TheoremCBlock Sarkozy.BlockFrame Sarkozy.PartVLaws Sarkozy.PartV
  Sarkozy.HsumProof Sarkozy.UpperComparison Sarkozy.PartVRecords Sarkozy.RecordExpansion Sarkozy.BlockSpecPaper Sarkozy.FirstStagePaper
  Sarkozy.CancellationSteps Sarkozy.BlockAnchor Sarkozy.MainAnchor Sarkozy.MainTarget
  Sarkozy.EnvelopesPaper Sarkozy.RecordInduction.BlockClosing Sarkozy.MiddleComparison
  Sarkozy.SignedComponents Sarkozy.ComparisonLawPaper Sarkozy.MiddleRecords Sarkozy.GramBracketPaper

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}

/-- The upper records and their price ledger, shared with the general prefix construction. -/
structure UpperRecordInputs (hW : Target.Weil) (A : LocalInputs) where
  upper : ∀ b, UpperLayer hW A b
  ledger : ∀ b t, (∑ j ∈ changedOf t, (upper b).cs j) ≤ ((UpperPrice.stateCap b.1 t).1 : ℝ) ∧
    (∑ j ∈ changedOf t, (upper b).ca j) ≤ ((UpperPrice.stateCap b.1 t).2 : ℝ)

noncomputable def selectedMiddleFolds (hW : Target.Weil) {b : Blk} :
    (S : PaperBlockSpec blockMap b) → specUpper S = false → FoldSpec hW S
  | .upper _, h => by contradiction
  | .middleUniform M, _ => ⟨paperComponents (SignedEstimates.paperMiddleEstimates hW b M.hne).toDC⟩
  | .middleIndividual M, _ => ⟨paperComponents (SignedEstimates.paperMiddleEstimates hW b M.hne).toDC⟩
  | .middleCoherent M, _ => ⟨paperComponents (SignedEstimates.paperMiddleEstimates hW b M.hne).toDC⟩

/-- Recover the constructor and the signs of its coefficients from the
physical record for this piece, including an individual or coherent root. -/
theorem middleSideGates (b : Blk) (i : Fin 33) (hs : blockSite b = .inl i) (d : ℝ)
    (hd : 0 ≤ (pieceWeights i).w .D * d - (pieceWeights i).v .D) :
    specUpper (spec A hW b) = false ∧ MiddleRefinement.SpecSign (spec A hW b) ∧
      MiddleRefinement.SpecGate d (spec A hW b) := by
  have h := spec_record A hW b i hs
  have hf := add_nonneg (pieceInputs_nonneg i).2.2.1 (pieceInputs_nonneg i).2.2.2.2.1
  generalize spec A hW b = S at h ⊢
  cases S with
  | upper _ => contradiction
  | middleUniform M | middleIndividual M | middleCoherent M =>
    have eqs := Option.some.inj h
    have hWgt := congrArg (fun v => v.2.1) eqs
    have hInp := congrArg (fun v => v.2.2) eqs
    have hw : M.W = pieceWeights i := hWgt
    have hI : M.I = pieceInputs i := hInp
    refine ⟨rfl, ?_, ?_⟩
    · change 0 ≤ M.I.f₁ + M.I.h₁
      rwa [hI]
    · change 0 ≤ M.W.w .D * d - M.W.v .D
      rwa [hw]

theorem middleSite_notUpper (b : Blk) (i : Fin 33) (hs : blockSite b = .inl i) :
    specUpper (spec A hW b) = false := by
  have h := spec_record A hW b i hs
  generalize spec A hW b = S at h ⊢
  cases S <;> first | rfl | contradiction

/-- The recorded comparison changes, using the least prime of the actual
block. Each price is the maximum of the optimal form norm and the chosen
piece price, so every form bracket holds before checking the ceilings. -/
noncomputable def middleData (κ : Fin 33 → MainFinal.MiddleConsts) (b : Blk) (i : Fin 33)
    (hs : blockSite b = .inl i) : SpecData hW firstInputs (spec A hW b) :=
  FoldSpec.toSpecDataM hW firstInputs MainFinal2.tPaper_nonneg MainFinal2.tPaper_le_one
    (firstInputs.bmin b) (κ i).sF (κ i).aF (κ i).ℓ (κ i).sE (κ i).aE (spec A hW b)
    (selectedMiddleFolds hW _ (middleSite_notUpper b i hs))

noncomputable def UpperRecordInputs.toPrefix (U : UpperRecordInputs hW A)
    (κ : Fin 33 → MainFinal.MiddleConsts) : PrefixFamily hW hMR hFour A where
  sixQueries := true
  upper := U.upper
  ledger := U.ledger
  middle b i hs := MiddleRefinement.atomOf hW firstInputs (spec A hW b) (middleData κ b i hs)

/-- Pointwise retained weight on the actual selected family. -/
theorem UpperRecordInputs.clique_weight (U : UpperRecordInputs hW A) (κ : Fin 33 → MainFinal.MiddleConsts)
    (q : PrefixCoord) (z : Slot → AtomLabel paperM0 (paperAtomMap blockMap) (.inl q)) :
    let atom := (U.toPrefix (hMR := hMR) (hFour := hFour) κ).toFamily.pre (.inl q)
    PaperClique.mixtureWeight atom z =
      if CliqueDeletion.queryEq MainAnchor.paperQueries z then 0 else (prefixAtomLaw blockMap q).weight z :=
  PaperClique.chosen_weight_congrLam blockMap q z
    (paperLam_inl hW (spec A hW) (TailCorrCore.tailInputsCorr hW hMR hFour) firstInputs q).symm

theorem UpperRecordInputs.pre_middle (U : UpperRecordInputs hW A) (κ : Fin 33 → MainFinal.MiddleConsts)
    (b : Blk) (i : Fin 33) (hs : blockSite b = .inl i) :
    (U.toPrefix (hMR := hMR) (hFour := hFour) κ).toFamily.pre (.inr b) =
      MiddleRefinement.atomOf hW firstInputs (spec A hW b) (middleData κ b i hs) := by
  let F := (U.toPrefix (hMR := hMR) (hFour := hFour) κ).toFamily
  change F.blockAt b (blockSite b) rfl = _
  have aux (s : Site) (h : blockSite b = s) (hi : s = .inl i) :
      F.blockAt b s h = MiddleRefinement.atomOf hW firstInputs _ (middleData κ b i hs) := by
    cases s with
    | inr _ => contradiction
    | inl _ => cases Sum.inl.inj hi; rfl
  exact aux _ rfl hs

/-- The two side coefficients by piece and the corresponding signed fold
Grams. Positivity of the added side coefficients is tested on just 33 rows. -/
structure MiddleSideInputs (hW : Target.Weil) (A : LocalInputs) (κ : Fin 33 → MainFinal.MiddleConsts) where
  left : Fin 33 → ℝ
  right : Fin 33 → ℝ
  left_gate : ∀ i, 0 ≤ (pieceWeights i).w .D * left i - (pieceWeights i).v .D
  right_gate : ∀ i, 0 ≤ (pieceWeights i).w .D * right i - (pieceWeights i).v .D
  grams : ∀ b i (hs : blockSite b = .inl i), MiddleRefinement.SpecSides hW firstInputs
    (left i) (right i) (spec A hW b) (middleData κ b i hs)

/-- The exchange of the two fold companions preserves their total charge
at each individual block. -/
def AtomRefinement.equalSideMass {X T : Type} [Fintype X] [DecidableEq X] [DecidableEq T]
    {N lam : SlotMeasure X} {change : T → SlotMeasure X} (r : AtomRefinement N lam change) : Prop :=
  ∀ sel : ℝ, ∑ k, r.left k * mass (r.diag k) * sel = ∑ k, r.right k * mass (r.diag k) * sel

variable {κ : Fin 33 → MainFinal.MiddleConsts} (U : UpperRecordInputs hW A)
  (S : MiddleSideInputs hW A κ)
local notation "I" => (U.toPrefix (hMR := hMR) (hFour := hFour) κ)

noncomputable def middleBracket (S : MiddleSideInputs hW A κ) (b : Blk) (i : Fin 33) (hs : blockSite b = .inl i) :
    {r : PhysicalAtomRefinement I 0 (.inl (.inr b)) // r.equalSideMass} := by
  let SD := middleData (A := A) (hW := hW) κ b i hs
  have gl := middleSideGates (hW := hW) (A := A) b i hs (S.left i) (S.left_gate i)
  have gr := middleSideGates (hW := hW) (A := A) b i hs (S.right i) (S.right_gate i)
  have hμ : reservedCut.Positive (signedIntegral ((spec A hW b).toAtom hW).law.weight) :=
    (prefixReference hW hMR hFour A).rp₀ (.inr b) reservedCut reservedCut_family
  let br := MiddleRefinement.blockRefinementOf hW firstInputs (S.left i) (S.right i) (spec A hW b)
    SD ((gramInputs A hW).protects b) hμ gl.1 gl.2.1 gl.2.2 gr.2.2 (S.grams b i hs)
  let Fam (a : PrefixAtom hW hMR hFour A (.inr b)) := {r : AtomRefinement
    ((gram hW hMR hFour A).N 0 (.inl (.inr b)))
    ((firstStagePaper blockMap decay (paperSelAt (paperAtomMap blockMap) decay)
      hW (spec A hW) (TailCorrCore.tailInputsCorr hW hMR hFour) firstInputs).lam 0 (.inl (.inr b)))
    a.Δ // r.equalSideMass}
  change Fam ((I).toFamily.pre (.inr b))
  rw [U.pre_middle κ b i hs]
  let r : AtomRefinement _ _ (MiddleRefinement.atomOf hW firstInputs _ SD).Δ :=
    { repl := br.repl
      K := br.IK
      left := br.kL
      right := br.kR
      left_nonneg := br.kL_nonneg
      right_nonneg := br.kR_nonneg
      diag := br.κK
      positive := br.κK_pos
      diagonal := br.κK_diag
      bracket := br.bracket }
  exact ⟨r, fun sel => MiddleRefinement.blockRefinementOf_LR hW firstInputs (S.left i) (S.right i)
    sel (spec A hW b) SD ((gramInputs A hW).protects b) hμ gl.1 gl.2.1 gl.2.2 gr.2.2 (S.grams b i hs)⟩

noncomputable def middleBracketAtSite (S : MiddleSideInputs hW A κ) (b : Blk) :
    ∀ (v : Site), blockSite b = v → v.isLeft →
      {r : PhysicalAtomRefinement I 0 (.inl (.inr b)) // r.equalSideMass}
  | .inl i, hs, _ => middleBracket U S b i hs
  | .inr _, _, h => by contradiction

/-- The signed matching refinement on the actual middle blocks. -/
noncomputable def signedMiddleRefinements (S : MiddleSideInputs hW A κ) : MiddleRefinements I :=
  fun b h => (middleBracketAtSite U S b _ rfl h).val

local notation "R" => (signedMiddleRefinements (hMR := hMR) (hFour := hFour) U S)
local notation "G" => (refinementOfMiddle I R)

/-- On every middle block, both signed matching brackets cost exactly the
same, also when the left and right side coefficients are different. -/
theorem signedMiddle_price_eq (b : Blk) (hm : (blockSite b).isLeft) :
    (G).priceL 0 (.inl (.inr b)) = (G).priceR 0 (.inl (.inr b)) := by
  have h : (middleAtBlock I R b).equalSideMass := by
    unfold middleAtBlock
    rw [dite_eq_left hm]
    exact (middleBracketAtSite U S b _ rfl hm).property
  exact congrArg (· + (G).otherPrice 0 (.inl (.inr b))) (h (UpperPrice.selection b))

/-- Three finite middle budgets for the signed comparison and its exchanged
matching diagonals. -/
structure SignedMiddleBudgets (d : LedgerInputs.Channel → ℝ) : Prop where
  sym : (12 / 2 ^ 70 + middleBlockSum (I).toFamily.symPrice) + MainFinalF1c.tailStTC ≤ d .sym
  skew : (12 / 2 ^ 70 + middleBlockSum (I).toFamily.skewPrice) + MainFinalF1c.tailAtTC ≤ d .skew
  matching : (12 / 2 ^ 70 + middleBlockSum (fun b => (G).priceL 0 (.inl (.inr b)))) +
    (MainFinalF1c.tailStTC + MainFinalF1c.tailAtTC) ≤ d .matching

theorem SignedMiddleBudgets.toFixedMiddleBudgets {d : LedgerInputs.Channel → ℝ}
    (B : SignedMiddleBudgets (hMR := hMR) (hFour := hFour) U S d) : FixedMiddleBudgets I R d := by
  have h : middleBlockSum (fun b => (G).priceL 0 (.inl (.inr b))) =
      middleBlockSum (fun b => (G).priceR 0 (.inl (.inr b))) := by
    unfold middleBlockSum
    exact sum_congr rfl fun b hb => signedMiddle_price_eq U S b (mem_filter.mp hb).2
  exact ⟨B.sym, B.skew, B.matching, h ▸ B.matching⟩

end Sarkozy.RecordInduction.Selected.Repair
