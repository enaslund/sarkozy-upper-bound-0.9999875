module

public import Supplement.PhysicalSelectedJointBackground
public import Supplement.PhysicalSelectedJointExpansion

/-! On the selected physical family the remaining joint estimate is a sum over nonempty
even-skew comparison choices and positive mean tags. The reference contributes exactly
one copy of the energy, and the signed first-stage background is charged once. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair

open Filter Finset Function Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor Sarkozy.MainAnchor
  Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.Structured Sarkozy.TheoremC Sarkozy.BracketEnergy
  Sarkozy.BlockSpecPaper Sarkozy.RecordInduction.BlockClosing Sarkozy.PaperFrame Sarkozy.FourierArithmetic
  Sarkozy.Functional Sarkozy.DensityChain Sarkozy.DensityChain2 Sarkozy.EnvelopeInputs Sarkozy.EnvelopeEnergiesPaper
  Sarkozy.IndexSupport Sarkozy.Comparison Sarkozy.DensityFibre Sarkozy.RecordInduction.Production
  Sarkozy.RecordExpansion Sarkozy.RecordExpansion.Choice Sarkozy.EnvelopesPaper
open scoped Topology BigOperators

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  {I : PrefixFamily hW hMR hFour A} {G : Refinement I.toFamily} {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (prefixOnly G) d)

local notation "D" => productionData H
local notation "blocks" => paperAtomMap blockMap
local notation "Fₗ" => blockLift paperM0 blocks paperTail
local notation "M₀" => modulus paperPr paperH
local notation "Qc" => cliqueConstant paperM0 paperEP

/-- The actual comparison change, after reflection kills all odd-skew words. -/
noncomputable def evenComparisonLoss (L : ℕ) (B : Finset ℤ) : ℝ :=
  open Classical in
  ∑ ω ∈ univ.filter (fun ω : Choice ((productionData H).CL.T L) => IsSelection ω),
    -term ((productionData H).FS.lam L) ((productionData H).CL.ζ L) (Fₗ L B) ω

theorem evenComparisonLoss_eq (L : ℕ) (B : Finset ℤ) :
    evenComparisonLoss H L B =
      energyFirst (productionData H).FS.lam Fₗ L B - energyComparison (productionData H).CL.ν Fₗ L B := by
  classical
  have he := energy_sub_eq_sum_selections reservedCut ((productionData H).nu_eq L) ((productionData H).GB.lam_sym L)
    (fun b t => isSymmetricAt_symPart reservedCut ((productionData H).CL.Δ L b t))
    (fun b t => isSkewAt_skewPart reservedCut ((productionData H).CL.Δ L b t)) (Fₗ L B)
  unfold evenComparisonLoss
  rw [sum_neg_distrib,←he]
  change _ = reservedCut.form (tensorLaw ((productionData H).FS.lam L)) _ _ -
    reservedCut.form (tensorLaw ((productionData H).CL.ν L)) _ _
  rw [form_barHalf_eq_diagonal,form_barHalf_eq_diagonal,neg_sub]

/-- Options distinguish the unchanged reference, the matching-side increment and
the individual reserved records of the actual positive Gram background. -/
abbrev PositiveMeanTag (L : ℕ) (b : ScaleAtom L) := Option (Option ((productionData H).GB.Iu L b))

noncomputable def positiveMeanAtom (left : Bool) (L : ℕ) (b : ScaleAtom L) :
    PositiveMeanTag H L b → TheoremCBlock.AtomMeasure paperM0 blocks paperTail L b
  | o => o.elim ((productionData H).R.law paperTail L b) (fun x => x.elim (intervalIncrement H left none L b) ((productionData H).GB.κu L b))

noncomputable def positiveMeanTerm (left : Bool) (L : ℕ) (B : Finset ℤ) (τ : ∀ b,PositiveMeanTag H L b) : ℝ :=
  reservedCut.form (tensorLaw fun b => positiveMeanAtom H left L b (τ b))
    (barHalf (Fₗ L B)) (barHalf (Fₗ L B))

theorem positiveMeanTerm_nonneg (left : Bool) (L : ℕ) (B : Finset ℤ) (τ : ∀ b,PositiveMeanTag H L b) :
    0 ≤ positiveMeanTerm H left L B τ := by
  refine (ReflectionCut.Positive.tensor (fun b => ?_)).nonneg _
  change reservedCut.Positive (positiveMeanAtom H left L b (τ b))
  rcases τ b with _|(_|i)
  · exact (productionData H).law_positive (Or.inr (Or.inr rfl)) L b
  · cases left
    · exact positive_sum_records _ _ ((productionData H).ME.cR_nonneg L b)
        ((productionData H).ME.κR_pos L b) ((productionData H).ME.κR_diag L b)
    · exact positive_sum_records _ _ ((productionData H).ME.cL_nonneg L b)
        ((productionData H).ME.κL_pos L b) ((productionData H).ME.κL_diag L b)
  · exact positive_of_nonneg_diagonal ((productionData H).GB.κu_pos L b i).1 ((productionData H).GB.κu_diag L b i)

/-- The expansion with the all-reference word removed. Every summand is nonnegative. -/
noncomputable def nonemptyMeanCredit (left : Bool) (L : ℕ) (B : Finset ℤ) : ℝ :=
  open Classical in ∑ τ ∈ univ.erase (fun b => (none : PositiveMeanTag H L b)),positiveMeanTerm H left L B τ

theorem physical_positive_mean_expansion (left : Bool) (L : ℕ) (B : Finset ℤ) :
    let Q := intervalIncrement H left none L
    let Z := barHalf (Fₗ L B)
    reservedCut.form (tensorLaw fun b => (productionData H).GB.N₀ L b + Q b) Z Z =
      (productionData H).Y L B + nonemptyMeanCredit H left L B := by
  intro Q Z
  exact tagged_expansion ((productionData H).R.law paperTail L) ((productionData H).GB.N₀ L) Q
    ((productionData H).GB.κu L) ((productionData H).GB.N₀_sub L) Z

/-- The square-conductor price charged for using the full positive mean expansion, averaged
over its two physical sides. -/
noncomputable def jointBackgroundPrice (L : ℕ) : ℝ :=
  let side (l : Bool) := ∏ b,(1+intervalIncrementPrice H l none L b)
  (productionData H).GB.Rerr*(side true+side false)/2

/-- The residual after booking the all-reference mean exactly, eliminating odd-skew comparison
words, and replacing the signed backgrounds on both sides by paid positive records. -/
def PositiveTagBound (h : ℝ) : Prop :=
  ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∃ c : ℝ, 0 ≤ c ∧
    Param.AtCounterexamples params (productionData H).Y fun L B =>
      63*evenComparisonLoss H L B -(nonemptyMeanCredit H true L B+nonemptyMeanCredit H false L B)/2 +
        (1+scaleU blockScale M₀ Qc stageTau L)*jointBackgroundPrice H L*(productionData H).Y L B ≤
      (64*h+e L)*(productionData H).Y L B + remainder c L B

private theorem lower_positive {b v y m : ℝ} (h : -b ≤ v-(y+m)) : y+m-b ≤ v := by linarith

private theorem combineTagged {v E₁ E₂ m₁ m₂ s y R p₁ p₂ h e r r' : ℝ}
    (hb : 63*v - (m₁+m₂)/2 + s*(R*(p₁+p₂)/2)*y ≤ (64*h+e)*y+r)
    (h₁ : y + m₁ - (s*y*R*p₁ + r') ≤ E₁) (h₂ : y + m₂ - (s*y*R*p₂+r') ≤ E₂) :
    63*v - (E₁+E₂)/2 ≤ (64*h-1+e)*y+(r+r') := by
  linarith only [hb,h₁,h₂]

/-- The physical positive-tag estimate suffices for the endpoint joint inequality. -/
theorem jointBound_of_positive_tags (hm : UnitChangeSites H (fun _ _ => True)) {h : ℝ}
    (htags : PositiveTagBound H h) : JointBound (productionData H) h := by
  obtain ⟨e,he,c,hc,ht⟩ := htags
  obtain ⟨c',hc',hg⟩ := physical_mean_positive_product H hm
  refine ⟨e,he,c+c',add_nonneg hc hc',?_⟩
  filter_upwards [ht,hg] with L hL hG
  intro C hC hind B hB hY
  let Y := (productionData H).Y L B
  let S := 1+scaleU blockScale M₀ Qc stageTau L
  let m (l : Bool) := nonemptyMeanCredit H l L B
  let p (l : Bool) := ∏ b,(1+intervalIncrementPrice H l none L b)
  let M (l : Bool) := if l then (productionData H).ME.ML else (productionData H).ME.MR
  have hside (l) : Y + m l - (S*Y*(productionData H).GB.Rerr*p l + remainder c' L B) ≤
      energyMean Fₗ (M l) L B := by
    have hh := (abs_le.mp (hG C hC hind B hB hY l)).1
    have hzero := physical_positive_mean_expansion H l L B
    dsimp only at hzero
    rw [hzero] at hh
    change -(S*Y*(productionData H).GB.Rerr*p l + remainder c' L B) ≤ energyMean Fₗ (M l) L B - (Y+m l) at hh
    exact lower_positive hh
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
  change 63 * _ - _/2 ≤ (64*h-1+e L)*Y + _
  exact combineTagged bound h₁ h₂

end Sarkozy.RecordInduction.Selected.Repair
