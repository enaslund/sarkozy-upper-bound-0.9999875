module

public import Supplement.PhysicalSelectedJointVarianceWords

/-! A physical closing residual in which every one-block fold or matching change
has already been bounded by its centred variance diagonal. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair

open Filter Finset Function Sarkozy.RecordExpansion Sarkozy.RecordExpansion.Choice Sarkozy.TheoremC Sarkozy.BlockFrame
  Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.BlockSpecPaper Sarkozy.CancellationSteps Sarkozy.BlockAnchor Sarkozy.MainAnchor
  Sarkozy.RecordInduction.BlockClosing Sarkozy.Comparison Sarkozy.OpsVariance Sarkozy.Variance
  Sarkozy.ClassInputsPaper Sarkozy.ClassBoundsPaper Sarkozy.EnvelopeSteps Sarkozy.Functional Sarkozy.MainTarget
  Sarkozy.PaperFrame Sarkozy.FourierArithmetic Sarkozy.Structured Sarkozy.DensityChain
  Sarkozy.DensityChain2 Sarkozy.EnvelopeInputs Sarkozy.EnvelopeEnergiesPaper Sarkozy.DensityFibre Sarkozy.IndexSupport
open scoped Topology

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A) {G : Refinement (U.toPrefix (hMR := hMR) (hFour := hFour) ChosenMiddle.prices).toFamily}
  {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (I := (U.toPrefix (hMR := hMR) (hFour := hFour) ChosenMiddle.prices).toFamily)
    (prefixOnly (I := U.toPrefix (hMR := hMR) (hFour := hFour) ChosenMiddle.prices) G) d)

local notation "blocks" => paperAtomMap blockMap
local notation "Fₗ" => blockLift paperM0 blocks paperTail
local notation "M₀" => modulus paperPr paperH
local notation "Qc" => cliqueConstant paperM0 paperEP

/-- Each word in the chosen set is charged at its physical variance diagonal instead
of its signed comparison integral. The other even words retain their exact sign. -/
noncomputable def varianceWordLoss (L : ℕ) (B : Finset ℤ) (W : Finset (Choice ((productionData H).CL.T L))) : ℝ :=
  open Classical in ∑ ω ∈ univ.filter (fun ω : Choice ((productionData H).CL.T L) => IsSelection ω),
    if ω ∈ W then nativeVariancePrice U H L B ω else
      -term ((productionData H).FS.lam L) ((productionData H).CL.ζ L) (Fₗ L B) ω

private theorem mixedLoss_le {T : Type} [Fintype T] [DecidableEq T] (p : T → Prop) [DecidablePred p]
    (w : Finset T) (t v : T → ℝ) (h : ∀ a,p a → a ∈ w → |t a| ≤ v a) :
    ∑ a ∈ univ.filter p,-t a ≤ ∑ a ∈ univ.filter p,if a ∈ w then v a else -t a := by
  apply sum_le_sum
  intro a ha
  split_ifs with hw
  · exact (neg_le_abs _).trans (h a (mem_filter.mp ha).2 hw)
  · exact le_rfl

theorem evenComparisonLoss_le_variance (L : ℕ) (B : Finset ℤ) (W : Finset (Choice ((productionData H).CL.T L)))
    (hW : ∀ ω ∈ W, NativeVarianceWord (hMR := hMR) (hFour := hFour) U L ω) :
    evenComparisonLoss H L B ≤ varianceWordLoss U H L B W := by
  classical
  unfold evenComparisonLoss varianceWordLoss
  exact mixedLoss_le (fun ω : Choice ((productionData H).CL.T L) => IsSelection ω) W _ _
    (fun ω he hw => nativeVariancePrice_bound U H L B ω he (hW ω hw))

noncomputable def filterBoth {T : Type} [Fintype T] (p q : T → Prop) : {S : Finset T // ∀ x ∈ S,q x} := by
  classical
  exact ⟨univ.filter (fun x => p x ∧ q x),fun _ hx => (mem_filter.mp hx).2.2⟩

/-- The mandatory one-block variance rows of the residual are precisely the native
fold and matching arms. All higher degrees can still use their joint class caps. -/
noncomputable def oneBlockVarianceFilter (L : ℕ) :
    {W : Finset (Choice ((productionData H).CL.T L)) // ∀ x ∈ W,NativeVarianceWord (hMR := hMR) (hFour := hFour) U L x} :=
  filterBoth (fun ω : Choice ((productionData H).CL.T L) => (Choice.support ω).card=1)
    (NativeVarianceWord (hMR := hMR) (hFour := hFour) U L)

noncomputable abbrev oneBlockVarianceWords (L : ℕ) := (oneBlockVarianceFilter U H L).val

def OneBlockVarianceTagBound (h : ℝ) : Prop :=
  ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∃ c : ℝ, 0 ≤ c ∧
    Param.AtCounterexamples params (productionData H).Y fun L B =>
      63*varianceWordLoss U H L B (oneBlockVarianceWords U H L) -(retainedTagCredit H true L B+retainedTagCredit H false L B)/2 +
        (1+scaleU blockScale M₀ Qc stageTau L)*retainedBackgroundPrice H L*(productionData H).Y L B ≤
      (64*h+e L)*(productionData H).Y L B + remainder c L B

/-- On all one-block native arms, the independent-half product has now been subtracted
from the diagonal giving the comparison upper bound. -/
theorem retainedTagBound_of_oneBlockVariance {h : ℝ} (hb : OneBlockVarianceTagBound U H h) :
    RetainedTagBound H h := by
  classical
  obtain ⟨e,he,c,hc,ht⟩ := hb
  refine ⟨e,he,c,hc,?_⟩
  filter_upwards [ht] with L hL
  intro C hC hi B hB hY
  have hv := evenComparisonLoss_le_variance U H L B (oneBlockVarianceWords U H L)
    (oneBlockVarianceFilter U H L).property
  have hmono {u v a b r : ℝ} (huv : u ≤ v) (hv : 63*v-a+b ≤ r) : 63*u-a+b ≤ r := by linarith only [huv,hv]
  exact hmono hv (hL C hC hi B hB hY)

end Sarkozy.RecordInduction.Selected.Repair
