module

public import Supplement.PhysicalSelectedJointReduction
public import Supplement.PhysicalSelectedJointTruncation

/-! The joint residual on the selected laws with an individual tag for each positive
middle or upper record. The physical mean and the signed first-stage Gram error have
already been evaluated in this formulation. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair

open Filter Finset Function Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor Sarkozy.MainAnchor
  Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.Structured Sarkozy.TheoremC Sarkozy.BracketEnergy
  Sarkozy.BlockSpecPaper Sarkozy.RecordInduction.BlockClosing Sarkozy.PaperFrame Sarkozy.FourierArithmetic
  Sarkozy.Functional Sarkozy.DensityChain Sarkozy.DensityChain2 Sarkozy.EnvelopeInputs Sarkozy.EnvelopeEnergiesPaper
  Sarkozy.IndexSupport Sarkozy.Comparison Sarkozy.DensityFibre Sarkozy.RecordInduction.Production
  Sarkozy.RecordExpansion Sarkozy.EnvelopesPaper
open scoped Topology BigOperators

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  {I : PrefixFamily hW hMR hFour A} {G : Refinement I.toFamily} {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (prefixOnly G) d)

local notation "D" => productionData H
local notation "blocks" => paperAtomMap blockMap
local notation "Fₗ" => blockLift paperM0 blocks paperTail
local notation "M₀" => modulus paperPr paperH
local notation "Qc" => cliqueConstant paperM0 paperEP

abbrev RetainedIndex (L : ℕ) (b : ScaleAtom L) :=
  (onOthers (prefixOnly G)).IK L b ⊕ ((productionData H).ME.IL L b ⊕ (productionData H).ME.IR L b)

/-- Weights of the actual four middle records or of an upper record from the chosen
side. Each retained matching orientation is distinguishable. -/
noncomputable def retainedMeanEntry (left : Bool) (L : ℕ) (b : ScaleAtom L) :
    RetainedIndex H L b → TheoremCBlock.AtomMeasure paperM0 blocks paperTail L b
  | .inl i => let M := onOthers (prefixOnly G)
              if jointSite b = some true then
                (if left then M.kL L b i else M.kR L b i) • M.κK L b i else 0
  | .inr (.inl i) => if jointSite b = some false ∧ left then
                          (productionData H).ME.cL L b i • (productionData H).ME.κL L b i else 0
  | .inr (.inr i) => if jointSite b = some false ∧ left = false then
                          (productionData H).ME.cR L b i • (productionData H).ME.κR L b i else 0

theorem retainedMeanEntry_sum (left : Bool) (L : ℕ) (b : ScaleAtom L) :
    (∑ i,retainedMeanEntry H left L b i) = retainedMeanIncrement H left L b := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  rcases h : jointSite b with _|(_|_) <;> cases left <;>
    simp [retainedMeanEntry,retainedMeanIncrement,jointCoreIncrement,h]
  all_goals rfl

theorem retainedMeanEntry_positive (left : Bool) (L : ℕ) (b : ScaleAtom L) (j : RetainedIndex H L b) :
    reservedCut.Positive (retainedMeanEntry H left L b j) := by
  let M := onOthers (prefixOnly G)
  rcases j with i|(i|i)
  · dsimp only [retainedMeanEntry]
    split_ifs
    · exact (positive_of_nonneg_diagonal (M.κK_pos L b i).1 (M.κK_diag L b i)).smul (M.kL_nonneg L b i)
    · exact (positive_of_nonneg_diagonal (M.κK_pos L b i).1 (M.κK_diag L b i)).smul (M.kR_nonneg L b i)
    · exact positive_zero _
  · dsimp only [retainedMeanEntry]
    split_ifs
    · exact (positive_of_nonneg_diagonal ((productionData H).ME.κL_pos L b i).1 ((productionData H).ME.κL_diag L b i)).smul
        ((productionData H).ME.cL_nonneg L b i)
    · exact positive_zero _
  · dsimp only [retainedMeanEntry]
    split_ifs
    · exact (positive_of_nonneg_diagonal ((productionData H).ME.κR_pos L b i).1 ((productionData H).ME.κR_diag L b i)).smul
        ((productionData H).ME.cR_nonneg L b i)
    · exact positive_zero _

/-- Reserved Gram records and retained matching increments as distinct summands. -/
noncomputable def retainedRecord (left : Bool) (L : ℕ) (b : ScaleAtom L) :
    ((productionData H).GB.Iu L b ⊕ RetainedIndex H L b) → TheoremCBlock.AtomMeasure paperM0 blocks paperTail L b :=
  Sum.elim ((productionData H).GB.κu L b) (retainedMeanEntry H left L b)

noncomputable def retainedTagCredit (left : Bool) (L : ℕ) (B : Finset ℤ) : ℝ :=
  taggedCredit ((productionData H).R.law paperTail L) (fun _ => 0) (retainedRecord H left L) (barHalf (Fₗ L B))

theorem retainedTagExpansion (left : Bool) (L : ℕ) (B : Finset ℤ) :
    let Z := barHalf (Fₗ L B)
    reservedCut.form (tensorLaw fun b => (productionData H).GB.N₀ L b + retainedMeanIncrement H left L b) Z Z =
      (productionData H).Y L B + retainedTagCredit H left L B := by
  intro Z
  let μ := (productionData H).R.law paperTail L
  let N := (productionData H).GB.N₀ L
  let Q := retainedMeanIncrement H left L
  have he (b) : (N b+Q b)-μ b = ∑ i,retainedRecord H left L b i := by
    rw [Fintype.sum_sum_type]
    simp only [retainedRecord,Sum.elim_inl,Sum.elim_inr,retainedMeanEntry_sum,←(productionData H).GB.N₀_sub]
    change (N b+Q b)-μ b = (N b-μ b)+Q b
    abel
  have hh := tagged_expansion μ (fun b => N b+Q b) (fun _ => 0) (retainedRecord H left L) he Z
  simp only [add_zero] at hh
  exact hh

/-- The part with nonempty positive tags in the jointly allocated mean approximation. -/
theorem retainedTagCredit_nonneg (left : Bool) (L : ℕ) (B : Finset ℤ) : 0 ≤ retainedTagCredit H left L B := by
  apply taggedCredit_nonneg _ _ _ (fun b => (productionData H).law_positive (Or.inr (Or.inr rfl)) L b)
    (fun _ => positive_zero _) _ _
  intro b j
  rcases j with i|i
  · exact positive_of_nonneg_diagonal ((productionData H).GB.κu_pos L b i).1 ((productionData H).GB.κu_diag L b i)
  · exact retainedMeanEntry_positive H left L b i

noncomputable def retainedBackgroundPrice (L : ℕ) : ℝ :=
  let p (left : Bool) := ∏ b,(1+retainedMeanPrice H left L b)
  (productionData H).GB.Rerr*(p true+p false)/2

/-- The residual after all odd comparison words, the mean reference word, and the
signed Gram background have been evaluated. Only the native middle replacement
records and finite upper increments occur in the positive credits and in the error. -/
def RetainedTagBound (h : ℝ) : Prop :=
  ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∃ c : ℝ, 0 ≤ c ∧
    Param.AtCounterexamples params (productionData H).Y fun L B =>
      63*evenComparisonLoss H L B -(retainedTagCredit H true L B+retainedTagCredit H false L B)/2 +
        (1+scaleU blockScale M₀ Qc stageTau L)*retainedBackgroundPrice H L*(productionData H).Y L B ≤
      (64*h+e L)*(productionData H).Y L B + remainder c L B

private theorem combineRetained {v E₁ E₂ m₁ m₂ s y R p₁ p₂ h e r r' : ℝ}
    (hb : 63*v - (m₁+m₂)/2 + s*(R*(p₁+p₂)/2)*y ≤ (64*h+e)*y+r)
    (h₁ : y + m₁ - (s*y*R*p₁ + r') ≤ E₁) (h₂ : y + m₂ - (s*y*R*p₂+r') ≤ E₂) :
    63*v - (E₁+E₂)/2 ≤ (64*h-1+e)*y+(r+r') := by
  linarith only [hb,h₁,h₂]

private theorem jointBound_of_retained_moments {h : ℝ} (htags : RetainedTagBound H h)
    (hm : ∀ left L b,RecordMoment (retainedMeanIncrement H left L b) params.densityExponent) :
    JointBound (productionData H) h := by
  obtain ⟨e,he,c,hc,ht⟩ := htags
  obtain ⟨c',hc',hg⟩ := physical_mean_retained H hm
  refine ⟨e,he,c+c',add_nonneg hc hc',?_⟩
  filter_upwards [ht,hg] with L hL hG
  intro C hC hind B hB hY
  let Y := (productionData H).Y L B
  let S := 1+scaleU blockScale M₀ Qc stageTau L
  let m (l : Bool) := retainedTagCredit H l L B
  let p (l : Bool) := ∏ b,(1+retainedMeanPrice H l L b)
  let M (l : Bool) := if l then (productionData H).ME.ML else (productionData H).ME.MR
  have hside (l) : Y + m l - (S*Y*(productionData H).GB.Rerr*p l + remainder c' L B) ≤
      energyMean Fₗ (M l) L B := by
    have hh := hG C hC hind B hB hY l
    dsimp only at hh
    rw [retainedTagExpansion] at hh
    exact hh
  have h₁ := hside true
  have h₂ := hside false
  change _ ≤ energyMean Fₗ (productionData H).ME.ML L B at h₁
  change _ ≤ energyMean Fₗ (productionData H).ME.MR L B at h₂
  have bound := hL C hC hind B hB hY
  change 63*evenComparisonLoss H L B -(m true+m false)/2 +
    S*((productionData H).GB.Rerr*(p true+p false)/2)*Y ≤ (64*h+e L)*Y+remainder c L B at bound
  rw [evenComparisonLoss_eq] at bound
  have hcard : Fintype.card Chamber = 6 := by decide
  rw [hcard]
  norm_num only [Nat.reducePow,Nat.cast_ofNat,Nat.reduceSub]
  rw [show remainder (c+c') L B = remainder c L B+remainder c' L B by unfold remainder; ring]
  exact combineRetained bound h₁ h₂

/-- The actual selected family needs only the even-word versus retained-positive-tag
estimate for its closing inequality. Both moment and error-production steps are internal. -/
theorem jointBound_of_retained_tags (U : UpperRecordInputs hW A) (S : MiddleSideInputs hW A ChosenMiddle.prices)
    {G₀ : Refinement (U.toPrefix (hMR := hMR) (hFour := hFour) ChosenMiddle.prices).toFamily}
    (hG : G₀ = refinementOfMiddle (U.toPrefix (hMR := hMR) (hFour := hFour) ChosenMiddle.prices)
      (signedMiddleRefinements (hMR := hMR) (hFour := hFour) U S))
    (H₀ : ComplementBounds (prefixOnly G₀) d) {h : ℝ} (htags : RetainedTagBound H₀ h) :
    JointBound (productionData H₀) h := by
  subst G₀
  exact jointBound_of_retained_moments H₀ htags (retainedMean_moment U S H₀)

end Sarkozy.RecordInduction.Selected.Repair
