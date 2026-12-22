module

public import Supplement.PhysicalMiddlePrices

/-! Charge the selected signed-side refinement on the physical middle block
at its own selection factor. -/

@[expose] public section

namespace Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle

open Finset Sarkozy.TheoremC Sarkozy.BlockFrame Sarkozy.PartVLaws Sarkozy.PartV
  Sarkozy.MiddleRefinement Sarkozy.UpperComparison Sarkozy.PartVRecords
  Sarkozy.RecordExpansion Sarkozy.BlockSpecPaper Sarkozy.FirstStagePaper
  Sarkozy.CancellationSteps Sarkozy.BlockAnchor Sarkozy.MainAnchor Sarkozy.MainTarget
  Sarkozy.EnvelopesPaper Sarkozy.RecordInduction.BlockClosing Sarkozy.MiddleComparison
  Sarkozy.ComparisonLawPaper Sarkozy.MainFinal Sarkozy.GramBracketPaper Sarkozy.MiddleRecords

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A) (S : MiddleSideInputs hW A prices)

local notation "I" => (U.toPrefix (hMR := hMR) (hFour := hFour) prices)
local notation "R" => (signedMiddleRefinements (hMR := hMR) (hFour := hFour) U S)
local notation "G" => (refinementOfMiddle I R)

private noncomputable abbrev At (b : Blk) (a : PrefixAtom hW hMR hFour A (.inr b)) :=
  AtomRefinement ((gram hW hMR hFour A).N 0 (.inl (.inr b)))
    ((firstStagePaper blockMap decay (paperSelAt (paperAtomMap blockMap) decay)
      hW (spec A hW) (TailCorrCore.tailInputsCorr hW hMR hFour) firstInputs).lam 0 (.inl (.inr b)))
    a.Δ

private noncomputable def localPrice {b : Blk} (a : PrefixAtom hW hMR hFour A (.inr b))
    (r : At b a) (sel : ℝ) : ℝ :=
  (∑ i, r.left i * mass (r.diag i) * sel) +
    ∑ t, if t ∈ r.repl then 0 else a.πt t .sym * sel + a.πt t .skew * sel

private theorem cast_price {b : Blk} (a a' : PrefixAtom hW hMR hFour A (.inr b))
    (e : a = a') (r : {v : At b a' // v.equalSideMass}) (sel : ℝ) :
    localPrice a (((congrArg (fun a₀ => {v : At (hMR := hMR) (hFour := hFour) b a₀ // v.equalSideMass}) e).mpr r).val) sel =
      (∑ t ∈ univ \ r.val.repl, (a'.πt t .sym + a'.πt t .skew)*sel) +
      ∑ i, r.val.left i*mass (r.val.diag i)*sel := by
  subst a'
  change localPrice a r.val sel = _
  rw [localPrice, add_comm]
  congr 1
  rw [show univ \ r.val.repl = univ.filter (fun t => t ∉ r.val.repl) by ext t; simp, sum_filter]
  apply sum_congr rfl
  intro t _
  by_cases ht : t ∈ r.val.repl
  · simp only [ht, not_true_eq_false, ite_true, ite_false]
  · simp only [ht, not_false_eq_true, ite_true, ite_false, add_mul]

noncomputable abbrev selectedRefinement (b : Blk) (i : Fin 33) (hs : blockSite b = .inl i) :=
  let gl := middleSideGates (hW := hW) (A := A) b i hs (S.left i) (S.left_gate i)
  let gr := middleSideGates (hW := hW) (A := A) b i hs (S.right i) (S.right_gate i)
  blockRefinementOf hW firstInputs (S.left i) (S.right i) (spec A hW b)
    (middleData prices b i hs) ((gramInputs A hW).protects b)
    ((prefixReference hW hMR hFour A).rp₀ (.inr b) reservedCut reservedCut_family)
    gl.1 gl.2.1 gl.2.2 gr.2.2 (S.grams b i hs)

/-- The price of the assembled physical bracket is the price of the
unreplaced records and the signed sides at the selected block law. -/
theorem selected_price_eq (b : Blk) (i : Fin 33) (hs : blockSite b = .inl i) :
    let r := selectedRefinement (hMR := hMR) (hFour := hFour) S b i hs
    let a := atomOf hW firstInputs (spec A hW b) (middleData prices b i hs)
    (G).priceL 0 (.inl (.inr b)) =
      (∑ t ∈ univ \ r.repl, (a.πt t .sym + a.πt t .skew)*UpperPrice.selection b) +
      ∑ k ∈ (@univ r.IK r.IKFintype), r.kL k*mass (r.κK k)*UpperPrice.selection b := by
  intro r a
  have hm : (blockSite b).isLeft := by simp [hs]
  change localPrice ((I).toFamily.pre (.inr b)) (middleAtBlock I R b) _ = _
  rw [middleAtBlock, dite_eq_left hm]
  have aux (s : Site) (hs' : blockSite b = s) (hl : s.isLeft) (he : s = .inl i) :
      (middleBracketAtSite (hMR := hMR) (hFour := hFour) U S b s hs' hl).val =
        (middleBracket U S b i hs).val := by
    cases s with
    | inl _ => cases Sum.inl.inj he; rfl
    | inr _ => contradiction
  rw [signedMiddleRefinements, aux _ rfl hm hs]
  let v : At (hMR := hMR) (hFour := hFour) b a :=
    { repl := r.repl, K := r.IK, finiteK := r.IKFintype, left := r.kL, right := r.kR
      left_nonneg := r.kL_nonneg, right_nonneg := r.kR_nonneg
      diag := r.κK, positive := r.κK_pos, diagonal := r.κK_diag, bracket := r.bracket }
  have heq : v.equalSideMass := by
    intro sel
    let gl := middleSideGates (hW := hW) (A := A) b i hs (S.left i) (S.left_gate i)
    let gr := middleSideGates (hW := hW) (A := A) b i hs (S.right i) (S.right_gate i)
    exact blockRefinementOf_LR hW firstInputs (S.left i) (S.right i) sel (spec A hW b)
      (middleData prices b i hs) ((gramInputs A hW).protects b)
      ((prefixReference hW hMR hFour A).rp₀ (.inr b) reservedCut reservedCut_family)
      gl.1 gl.2.1 gl.2.2 gr.2.2 (S.grams b i hs)
  exact cast_price (hMR := hMR) (hFour := hFour) ((I).toFamily.pre (.inr b)) a (U.pre_middle prices b i hs) ⟨v,heq⟩
    (UpperPrice.selection b)

end Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle
