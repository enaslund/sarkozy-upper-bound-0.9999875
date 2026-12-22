module

public import Supplement.PhysicalSelectedFiniteUpperMean

/-! At a first failure, pass from the signed first-stage Gram exterior to its
positive part only on the retained supports that meet a finite upper block.
The error therefore has an upper factor with its constant term removed. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.FiniteUpper

open Filter Finset Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor Sarkozy.MainAnchor
  Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.Structured Sarkozy.TheoremC Sarkozy.BlockSpecPaper
  Sarkozy.RecordInduction.BlockClosing Sarkozy.PaperFrame Sarkozy.FourierArithmetic
  Sarkozy.Functional Sarkozy.Comparison Sarkozy.RecordExpansion Sarkozy.RecordInduction.Production
  Sarkozy.EnvelopeInputs Sarkozy.EnvelopeEnergiesPaper Sarkozy.BracketEnergy
  Sarkozy.IndexSupport Sarkozy.DensityFibre Sarkozy.DensityChain2

set_option synthInstance.maxSize 1024
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024
set_option linter.constructorNameAsVariable false

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  {I : PrefixFamily hW hMR hFour A} {G : Refinement I.toFamily} {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (prefixOnly G) d)

local notation "blocks" => paperAtomMap blockMap
local notation "Fₗ" => blockLift paperM0 blocks paperTail
local notation "mods" => crtModuli paperM0 blocks paperTail
local notation "M₀" => modulus paperPr paperH
local notation "Qc" => cliqueConstant paperM0 paperEP
local notation "PI" => FiniteLaw.uniform PhysicalQueryIndices

private theorem average_diagonal {J Ω X : Type} [Fintype J] [Fintype Ω] [Fintype X]
    (μ : FiniteLaw J) (ν : FiniteLaw Ω) (F : X → ℝ) (K : SlotMeasure X) :
    averagedCut μ ν (fun _ _ => barHalf F) K = diagonalIntegral K F := by
  change μ.expect (fun _ => ν.expect (fun _ => reservedCut.form K (barHalf F) (barHalf F))) = _
  rw [FiniteLaw.expect_const,FiniteLaw.expect_const,form_barHalf_eq_diagonal]

private theorem at_empty (L : ℕ) (B : Finset ℤ) (K : ∀ b,TheoremCBlock.AtomMeasure paperM0 blocks paperTail L b) :
    averagedCut physicalQueryLaw (PI) (physicalHalf H L B true (some ∅)) (tensorLaw K) =
      diagonalIntegral (tensorLaw K) (Fₗ L B) := by
  have he : physicalHalf H L B true (some ∅) = fun _ _ => barHalf (Fₗ L B) :=
    funext fun j => funext fun ω => physicalHalf_empty H L B j ω
  rw [he]
  exact average_diagonal _ _ _ _

/-- The exact remaining first-stage coefficient on the selected supports. -/
noncomputable def gramPrice (left : Bool) (L : ℕ) :=
  (productionData H).GB.Rerr *
    ((∏ a ∈ blockSites L \ sites L, (1+retainedMeanPrice H left L a)) *
      ((∏ a ∈ sites L,(1+retainedMeanPrice H left L a)) - 1))

private theorem sum_errors {J : Type} (s : Finset J) (x y w : J → ℝ) (b r : ℝ) (n : ℕ)
    (hr : 0 ≤ r) (hn : s.card ≤ n) (h : ∀ f ∈ s, |x f-y f| ≤ b*w f + r) :
    |(∑ f∈s,x f) - ∑ f∈s,y f| ≤ b*(∑ f∈s,w f) + (n:ℝ)*r := by
  rw [←sum_sub_distrib]
  have e := (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum h)
  rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul] at e
  have hn' : (s.card:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  exact e.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hn' hr))

private theorem selected_gram (hm : ∀ left L a,RecordMoment (retainedMeanIncrement H left L a) params.densityExponent) :
    ∃ c : ℝ, 0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y fun L B =>
      ∀ left : Bool, |retainedUpper H false left L B - retainedUpper H true left L B| ≤
        ((1+scaleU blockScale M₀ Qc stageTau L)*(productionData H).Y L B)*gramPrice H left L + remainder c L B := by
  classical
  obtain ⟨c,hc,hh⟩ := production_gram_error_selections_on H (fun _ _ => True)
  let n := 2^(Fintype.card Blk)
  refine ⟨(n:ℝ)*c,mul_nonneg (Nat.cast_nonneg _) hc,?_⟩
  filter_upwards [hh] with L stage
  intro C hC hind B hB hY left
  let K := retainedMeanIncrement H left L
  let p := retainedMeanPrice H left L
  let b := (1+scaleU blockScale M₀ Qc stageTau L)*(productionData H).Y L B
  let W := marked (blockSites L) (sites L)
  have raw a : mass (K a) ≤ LargeSums.incPrice (productionData H) L a := by
    have h := (retainedMean_facts H left L a).2.2.form_le (fun _ => 1)
    rw [form_one_one,form_one_one] at h
    exact h.trans (intervalIncrement_raw_price H left none L a)
  have hp a : 0 ≤ p a := mul_nonneg
    (TheoremCBlock.ComparisonData.mass_nonneg_of_nonneg (retainedMean_facts H left L a).1.1)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hq := stage C hC hind B hB hY true (some ∅) K p
    (fun a => (retainedMean_facts H left L a).1) raw (fun a _ => hm left L a) hp (fun _ => le_rfl)
  have h (f : ScaleAtom L → Bool) : |retainedWord H false left L B f - retainedWord H true left L B f| ≤
      (b*(productionData H).GB.Rerr) * maskWeight p f + remainder c L B := by
    have e := hq.2 f (fun _ _ => trivial)
    simp only [at_empty,physicalInterval,Option.map_some,ite_true,intervalPrice,card_empty,pow_zero,mul_one] at e
    change _ ≤ (b * maskWeight p f) * (productionData H).GB.Rerr + remainder c L B at e
    exact e.trans_eq (by ring)
  have nW : W.card ≤ n := (marked_card (blockSites L) (sites L)).trans_eq (by rw [blockSites_card])
  have hr : 0 ≤ remainder c L B := mul_nonneg (mul_nonneg hc (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (density_nonneg _ _)
  have hh := sum_errors W _ _ _ _ _ n hr nW (fun f _ => h f)
  change |retainedUpper H false left L B - retainedUpper H true left L B| ≤
    (b*(productionData H).GB.Rerr)*(∑ f ∈ marked (blockSites L) (sites L), maskWeight p f) + (n:ℝ)*remainder c L B at hh
  rw [marked_weight _ _ _ (sites_subset_blocks L)] at hh
  unfold gramPrice
  apply hh.trans_eq
  change (b * _)*_ + (n:ℝ)*remainder c L B = b*(_*_) + remainder ((n:ℝ)*c) L B
  unfold remainder
  ring

/-- Physical upper mean credit on the selected family at every first failure.
Both the pure-upper and mixed middle/upper supports are retained. The two
unit moments are derived from the chosen records. -/
theorem positiveUpper_le_mean (U : UpperRecordInputs hW A) (S : MiddleSideInputs hW A ChosenMiddle.prices)
    (H : ComplementBounds (prefixOnly (refinementOfMiddle (U.toPrefix (hMR := hMR) (hFour := hFour) ChosenMiddle.prices)
      (signedMiddleRefinements (hMR := hMR) (hFour := hFour) U S))) d) :
    ∃ c : ℝ, 0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y fun L B =>
      ∀ left : Bool, retainedUpper H true left L B -
        (((1+scaleU blockScale M₀ Qc stageTau L)*(productionData H).Y L B)*gramPrice H left L + remainder c L B)
        ≤ changedEnergy H (side left) L B := by
  obtain ⟨c,hc,h⟩ := selected_gram H (retainedMean_moment U S H)
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with L hl
  intro C hC hind B hB hY left
  have e := (abs_le.mp (hl C hC hind B hB hY left)).1
  exact (by linarith only [e] : _ ≤ retainedUpper H false left L B).trans (retainedUpper_le_changedMean H left L B)

end Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
