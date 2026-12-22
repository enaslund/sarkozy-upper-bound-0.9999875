module

public import Supplement.PhysicalSelectedJointTensor
public import Supplement.PhysicalProductionAllEnergies

/-! The change from the signed Gram background to its positive expansion in the actual
mean energies. The error uses the square-conductor prices of the retained spectators. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair

open Filter Finset Function Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor Sarkozy.MainAnchor
  Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.Structured Sarkozy.TheoremC Sarkozy.BracketEnergy
  Sarkozy.BlockSpecPaper Sarkozy.RecordInduction.BlockClosing Sarkozy.PaperFrame Sarkozy.FourierArithmetic
  Sarkozy.Functional Sarkozy.DensityChain Sarkozy.DensityChain2 Sarkozy.EnvelopeInputs Sarkozy.EnvelopeEnergiesPaper
  Sarkozy.IndexSupport Sarkozy.Comparison Sarkozy.DensityFibre Sarkozy.RecordInduction.Production
  Sarkozy.TheoremCBlock.Structured

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  {I : PrefixFamily hW hMR hFour A} {G : Refinement I.toFamily} {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (prefixOnly G) d)

local notation "D" => productionData H
local notation "blocks" => paperAtomMap blockMap
local notation "mods" => crtModuli paperM0 blocks paperTail
local notation "M₀" => modulus paperPr paperH
local notation "Qc" => cliqueConstant paperM0 paperEP
local notation "PI" => FiniteLaw.uniform PhysicalQueryIndices
local notation "Fₗ" => blockLift paperM0 blocks paperTail

/-- With empty active support the fixed-interval half-function is the unchanged lift,
at every revealed depth and every query index. -/
theorem physicalHalf_empty (L : ℕ) (B : Finset ℤ) (j : Chamber → QueryDepth paperPr paperH)
    (ω : PhysicalQueryIndices) :
    physicalHalf H L B true (some ∅) j ω = barHalf (Fₗ L B) := by
  let hcpr := index_coprime_block D
  let u := (productionData H).S.Q.u
  let φ := TheoremCBlock.wrapSourceInput paperM0 blocks paperTail paperPr paperH hcpr L B (∅ : Finset Chamber)
  simp only [physicalHalf,↓reduceIte,TheoremCBlock.wrapSourceHalf]
  rw [queryReveal_productHalf]
  have hφ (e : Chamber) (x) : revealedSlot j φ e (ω e) x = Fₗ L B x := by
    rw [revealedSlot_eq_fibre hcpr]
    simp only [φ,TheoremCBlock.wrapSourceInput,notMem_empty,↓reduceIte,sum_const,nsmul_eq_mul]
    rw [←mul_assoc,inv_mul_cancel₀ (fibre_card_pos _ _).ne',one_mul]
  funext x
  change (∏ e,revealedSlot j φ e (ω e) (x (u e))) * ∏ v ∈ univ \ univ.image u,Fₗ L B (x v) = ∏ v,Fₗ L B (x v)
  simp only [hφ]
  have he : ∏ v ∈ univ.image u,Fₗ L B (x v) = ∏ e,Fₗ L B (x (u e)) :=
    prod_image (fun _ _ _ _ heq => (productionData H).S.Q.hu heq)
  rw [←he,mul_comm,prod_sdiff (subset_univ _)]

private theorem averagedCut_const {J Ω X : Type} [Fintype J] [Fintype Ω] [Fintype X]
    (μ : FiniteLaw J) (ν : FiniteLaw Ω) (Z : (reservedCut.Half → X) → ℝ) (K : SlotMeasure X) :
    averagedCut μ ν (fun _ _ => Z) K = reservedCut.form K Z Z := by
  change μ.expect (fun _ => ν.expect (fun _ => reservedCut.form K Z Z)) = _
  rw [FiniteLaw.expect_const,FiniteLaw.expect_const]

private theorem whole_mean (L : ℕ) (B : Finset ℤ) (K : ∀ b,TheoremCBlock.AtomMeasure paperM0 blocks paperTail L b) :
    averagedCut physicalQueryLaw (PI) (physicalHalf H L B true (some ∅)) (tensorLaw K) =
      reservedCut.form (tensorLaw K) (barHalf (Fₗ L B)) (barHalf (Fₗ L B)) := by
  have he : physicalHalf H L B true (some ∅) = fun _ _ => barHalf (Fₗ L B) :=
    funext fun j => funext fun ω => physicalHalf_empty H L B j ω
  rw [he]
  exact averagedCut_const physicalQueryLaw (PI) (barHalf (Fₗ L B)) (tensorLaw K)

/-- Uniform two-sided replacement at the actual mean test, for arbitrary selected positive
spectators of unit moment, including the empty selection. The conductor factor of the empty
test is exactly one. -/
theorem physical_mean_background :
    ∃ c : ℝ, 0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y (fun L B =>
      ∀ (Q : ∀ b,TheoremCBlock.AtomMeasure paperM0 blocks paperTail L b) (p : ScaleAtom L → ℝ),
      (∀ b,IsPositiveRecord (Q b)) → (∀ b,mass (Q b) ≤ LargeSums.incPrice D L b) →
      (∀ b,RecordMoment (Q b) params.densityExponent) → (∀ b,0 ≤ p b) →
      (∀ b,mass (Q b)*((leastSquare (mods L b):ℕ):ℝ)^decay ≤ p b) →
      let Z := barHalf (Fₗ L B)
      |reservedCut.form (tensorLaw fun b => (productionData H).GB.N L b + Q b) Z Z -
        reservedCut.form (tensorLaw fun b => (productionData H).GB.N₀ L b + Q b) Z Z| ≤
        ((1+scaleU blockScale M₀ Qc stageTau L)*(productionData H).Y L B*(productionData H).GB.Rerr) *
          (∏ b,(1+p b)) + c*(L:ℝ)^(-cancellationDecay)*density (blockScale*L) B) := by
  obtain ⟨c,hc,h⟩ := production_gram_error_on H (fun _ _ => True)
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with L hL
  intro C hC hind B hB hY Q p hQ hraw hm hp hprice
  have hh := hL C hC hind B hB hY true (some ∅) Q p hQ hraw (fun b _ => hm b) hp hprice
  change |averagedCut physicalQueryLaw (PI) (physicalHalf H L B true (some ∅)) (tensorLaw _) -
    averagedCut physicalQueryLaw (PI) (physicalHalf H L B true (some ∅)) (tensorLaw _)| ≤ _ at hh
  simp only [ite_true,whole_mean,physicalInterval,Option.map_some,intervalPrice,card_empty,pow_zero,mul_one] at hh
  exact hh

/-- The unit moments needed here hold on all sites of the selected comparison, also at
the small square-clique primes. -/
theorem joint_selected_unit_sites (U : UpperRecordInputs hW A) (S : MiddleSideInputs hW A ChosenMiddle.prices)
    (H' : ComplementBounds (prefixOnly (refinementOfMiddle (U.toPrefix (hMR := hMR) (hFour := hFour)
      ChosenMiddle.prices) (signedMiddleRefinements (hMR := hMR) (hFour := hFour) U S))) d) :
    UnitChangeSites H' (fun _ _ => True) :=
  production_all_unit_sites (hMR := hMR) (hFour := hFour) U S rfl H'

/-- Actual full left and right positive mean products, before discarding any tagged terms.
The difference from the signed means is bounded at the same physical scale. -/
theorem physical_mean_positive_product (hm : UnitChangeSites H (fun _ _ => True)) :
    ∃ c : ℝ, 0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y (fun L B =>
      ∀ left : Bool,
      let Q := intervalIncrement H left none L
      let p := intervalIncrementPrice H left none L
      let M := if left then (productionData H).ME.ML else (productionData H).ME.MR
      let Z := barHalf (Fₗ L B)
      |energyMean Fₗ M L B - reservedCut.form (tensorLaw fun b => (productionData H).GB.N₀ L b + Q b) Z Z| ≤
        ((1+scaleU blockScale M₀ Qc stageTau L)*(productionData H).Y L B*(productionData H).GB.Rerr) *
          (∏ b,(1+p b)) + c*(L:ℝ)^(-cancellationDecay)*density (blockScale*L) B) := by
  obtain ⟨c,hc,h⟩ := physical_mean_background H
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with L hh
  intro C hC hind B hB hY left Q p M Z
  have hnorm (b) : RecordMoment (Q b) params.densityExponent := recordMoment_of_variation _
    (intervalIncrement_positive H left none L b).1 _ (hm L b trivial _ (intervalChange H left none L b))
  have h₁ := hh C hC hind B hB hY Q p (intervalIncrement_positive H left none L)
    (intervalIncrement_raw_price H left none L) hnorm (intervalIncrementPrice_nonneg H left none L)
    (interval_record_conductor_price H left none L)
  cases left <;> exact h₁

end Sarkozy.RecordInduction.Selected.Repair
