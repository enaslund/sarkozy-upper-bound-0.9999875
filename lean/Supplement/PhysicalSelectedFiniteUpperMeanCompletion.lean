module

public import Supplement.PhysicalSelectedFiniteUpperExponential
public import Supplement.PhysicalSelectedFiniteUpperPacketSeries
public import Supplement.PhysicalSelectedJointVerifiedCharges
import all Supplement.PhysicalSelectedJointAssignedTotals
import all Supplement.PhysicalSelectedFiniteUpperPacketSum

/-! The full nonempty-upper diagonal cost less its actual mean credit.
After completing positive residuals, its subtracted term is exactly
64 times the finite-upper allocation in the manuscript. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.FiniteUpper

open Filter Finset Sarkozy.Allocation Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.TheoremC Sarkozy.BlockSpecPaper
  Sarkozy.FirstStagePaper Sarkozy.MainAnchor Sarkozy.BlockAnchor Sarkozy.CancellationSteps Sarkozy.MainTarget
  Sarkozy.RecordExpansion Sarkozy.RecordExpansion.Choice Sarkozy.BlockFrame Sarkozy.PartVRecords Sarkozy.Functional
  Sarkozy.TheoremCBlock Sarkozy.BracketEnergy Sarkozy.MiddleRefinement Sarkozy.DensityChain2 Sarkozy.DensityChain
  Sarkozy.IndexSupport Sarkozy.FourierArithmetic Sarkozy.EnvelopeInputs Sarkozy.RecordInduction.BlockClosing
  Sarkozy.RecordInduction.Production Sarkozy.EnvelopeEnergiesPaper Sarkozy.DensityFibre Sarkozy.Structured ChosenMiddle

set_option maxRecDepth 16384
set_option linter.constructorNameAsVariable false
set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 1024

open Classical

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A) (g : FoldGrams hW A) {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (prefixOnly (refinementOfMiddle (U.toPrefix (hMR := hMR) (hFour := hFour) prices)
    (signedMiddleRefinements (hMR := hMR) (hFour := hFour) U (sideInputs hW A g)))) d)

local notation "D" => productionData H
local notation "blocks" => paperAtomMap blockMap
local notation "mods" => crtModuli paperM0 blocks paperTail

local notation "M₀" => modulus paperPr paperH
local notation "Qc" => cliqueConstant paperM0 paperEP

open Sarkozy.ClassData

theorem upperParityCap_nonneg (odd : Bool) : 0 ≤ upperParityCap odd := by
  cases odd
  · exact sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le (Real.one_le_exp_iff.mpr (by norm_num)) (Real.one_le_cosh _))
  · exact mul_nonneg (Real.exp_pos _).le (Real.sinh_nonneg_iff.mpr (by norm_num))

/-- Section 32 uses these slightly larger common assignments in both
the gross cost and the mean part of the closing ledger. -/
noncomputable def publishedUpperParity (odd : Bool) :=
  if odd then Real.exp (LedgerInputs.symUpper:ℝ)*Real.sinh (LedgerInputs.skewUpper:ℝ)
  else Real.exp (LedgerInputs.symUpper:ℝ)*Real.cosh (LedgerInputs.skewUpper:ℝ)-1

theorem parityCap_le_published (odd : Bool) : upperParityCap odd ≤ publishedUpperParity odd := by
  have hs : (0.008718625886:ℝ) ≤ (LedgerInputs.symUpper:ℝ) := by norm_num [LedgerInputs.symUpper]
  have ha : (0.002868387576:ℝ) ≤ (LedgerInputs.skewUpper:ℝ) := by norm_num [LedgerInputs.skewUpper]
  cases odd
  · apply sub_le_sub_right
    exact mul_le_mul (Real.exp_le_exp.mpr hs) (Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg (by norm_num : (0:ℝ)≤0.002868387576),abs_of_nonneg ((by norm_num : (0:ℝ)≤0.002868387576).trans ha)];exact ha)) (Real.cosh_pos _).le (Real.exp_pos _).le
  · exact mul_le_mul (Real.exp_le_exp.mpr hs) (Real.sinh_le_sinh.mpr ha) (Real.sinh_nonneg_iff.mpr (by norm_num)) (Real.exp_pos _).le

private theorem fixed_nonneg (w : Target.Weil) (n : ℕ) : 0≤fixedUpperParityPrice w n :=
  sum_nonneg fun _ _ => middlePacketPrice_nonneg w n _ _

/-- Gross series of the allocated diagonals before the physical mean is
subtracted. The two coefficients use just the finite upper assignments. -/
noncomputable def upperGrossValue (X V G : ℝ) :=
  63*Real.exp (V+G)*(publishedUpperParity false*(Real.cosh X+X*Real.sinh X)+
    publishedUpperParity true*(Real.sinh X+X*Real.cosh X))

/-- The value of Delta_u in Section 24a, in the manuscript's normalization. -/
noncomputable def finiteUpperMeanValue (X V G : ℝ) :=
  let y := (sigmaQ:ℝ)*X
  (publishedUpperParity false*(Real.cosh y*upperMeanBackground false V G+X*Real.sinh y*upperMeanBackground true V G)+
   publishedUpperParity true*(Real.sinh y*upperMeanBackground false V G+X*Real.cosh y*upperMeanBackground true V G))/64

theorem upper_net_value (X V G : ℝ) :
    publishedUpperParity false*upperParityExponential false X V G+publishedUpperParity true*upperParityExponential true X V G =
      upperGrossValue X V G-64*finiteUpperMeanValue X V G := by
  simp only [upperParityExponential,parityExp,Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_false,ite_true,
    upperGrossValue,finiteUpperMeanValue]
  ring

private theorem combine {J K : Type} (S : Finset J) (Q : J → Finset K) (a b : J → K → ℝ) (c d : ℝ) :
    (∑ j∈S,∑ k∈Q j,(c*a j k+d*b j k))=c*(∑ j∈S,∑ k∈Q j,a j k)+d*(∑ j∈S,∑ k∈Q j,b j k) := by
  simp only [sum_add_distrib,mul_sum]

private theorem upper_term_mono {X V G x v g : ℝ} (sk : ℕ) (d : BlockDegrees)
    (hX : 0≤X) (hV : 0≤V) (hG : 0≤G) (hx : X≤x) (hv : V≤v) (hg : G≤g) :
    completedUpperTerm sk X V G d ≤ completedUpperTerm sk x v g d := by
  have hm := completed_pattern_mono hX hV hG hx hv hg
  have hp (e : BlockDegrees) : 0≤completedPattern X V G e := by unfold completedPattern;positivity
  unfold completedUpperTerm
  apply mul_le_mul_of_nonneg_left _ (upperDegreeRate_nonneg _ _)
  split_ifs
  · exact hm _
  · exact le_rfl
  · exact mul_le_mul hx (hm _) (hp _) (hX.trans hx)

theorem parity_bound_of_charges (w : Target.Weil) (odd : Bool) {x v g : ℝ}
    (hx : (physicalMiddleTotals w).1≤x) (hv : (physicalMiddleTotals w).2.1≤v) (hg : (physicalMiddleTotals w).2.2≤g) :
    upperParityCap odd*fixedUpperParityPrice w odd.toNat ≤ publishedUpperParity odd*upperParityExponential odd x v g := by
  let T := physicalMiddleTotals w
  let S := allFixedMiddlePatterns.image patternDegrees
  obtain ⟨hX,hV,hG⟩ := physicalMiddleTotals_nonneg w
  have move : (∑ d∈S,completedUpperTerm odd.toNat T.1 T.2.1 T.2.2 d)≤∑ d∈S,completedUpperTerm odd.toNat x v g d :=
    sum_le_sum fun d _ => upper_term_mono odd.toNat d hX hV hG hx hv hg
  have price := (fixedUpperParityPrice_le_degrees w odd.toNat).trans (move.trans (completedUpper_le_exponential odd S x v g
    (hX.trans hx) (hV.trans hv) (hG.trans hg)))
  exact mul_le_mul (parityCap_le_published odd) price (fixed_nonneg w _) ((upperParityCap_nonneg odd).trans (parityCap_le_published odd))

theorem physical_price_le_assigned (w : Target.Weil) (L : ℕ) {x v g : ℝ}
    (hx : (physicalMiddleTotals w).1≤x) (hv : (physicalMiddleTotals w).2.1≤v) (hg : (physicalMiddleTotals w).2.2≤g) :
    (∑ f∈masks (middleSites L),∑ s∈compatibleMeanChoices f,
      (upperParityCap false*middlePacketPrice w 0 f s+upperParityCap true*middlePacketPrice w 1 f s)) ≤
      upperGrossValue x v g-64*finiteUpperMeanValue x v g := by
  rw [←upper_net_value,combine _ _ (middlePacketPrice w 0) (middlePacketPrice w 1),middlePacketSum_eq_fixed,middlePacketSum_eq_fixed]
  exact add_le_add (parity_bound_of_charges w false hx hv hg) (parity_bound_of_charges w true hx hv hg)

/-- At the ledger's assigned resources this is precisely its finite-upper
mean allocation. The generic charge is outside less invariant mass. -/
theorem finiteUpperMeanValue_ledger (d : LedgerInputs.Channel → ℝ) :
    finiteUpperMeanValue (d .arm) (d .invariant) (d .outside-d .invariant)=(LedgerInputs.ledger d).deltaUpper := by
  simp only [finiteUpperMeanValue,publishedUpperParity,upperMeanBackground,LedgerInputs.ledger,LedgerInputs.side,
    LedgerInputs.rhoFactor,LedgerInputs.zetaFactor,Bool.false_eq_true,ite_false,ite_true,
    show d .invariant+(d .outside-d .invariant)=d .outside by ring]

/-- Price every assigned upper diagonal on each physical side at the first
failure. The same density-error constant works at every scale. -/
theorem gross_minus_credit_le_exponential (bmor : Target.BMOR) (anchor : StagePrice.AnchorCharges) :
    ∃ c : ℝ,0 ≤ c ∧ Param.AtCounterexamples params (D).Y (fun L B =>
      ∀ left : Bool,63*grossDiagonal U g H left L B-parityCredit U g H left L B ≤
        (upperGrossValue PublishedMiddlePrice.x PublishedMiddlePrice.v PublishedMiddlePrice.g-
          64*finiteUpperMeanValue PublishedMiddlePrice.x PublishedMiddlePrice.v PublishedMiddlePrice.g)*
          ((1+scaleU blockScale M₀ Qc stageTau L)*(D).Y L B+c*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B)) := by
  obtain ⟨hx,hv,hg⟩ := PublishedMiddlePrice.verified_charges hW anchor
  obtain ⟨c,hc,ht⟩ := gross_minus_credit_le U g H bmor
  refine ⟨c,hc,?_⟩
  filter_upwards [ht] with L hL
  intro C hC hi B hB hY left
  have hz : 0 ≤ (1+scaleU blockScale M₀ Qc stageTau L)*(D).Y L B+c*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B :=
    add_nonneg (mul_nonneg (add_nonneg zero_le_one (scaleU_nonneg _ _ _ _ _)) (Param.counterexample_pos params hC hY).le)
      (mul_nonneg (mul_nonneg hc (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (density_nonneg _ B))
  exact (hL C hC hi B hB hY left).trans (mul_le_mul_of_nonneg_right (physical_price_le_assigned hW L hx hv hg) hz)

end Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
