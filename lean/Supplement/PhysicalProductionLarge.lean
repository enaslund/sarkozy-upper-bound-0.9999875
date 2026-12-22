module

public import Supplement.PhysicalProductionTermEnergy
public import Sarkozy.DensityChain2.Summability
public import Sarkozy.DensityChain2.PaperData
public import Sarkozy.LargeSums.Fix

/-! The large-conductor remainder of the matching and wrapping energies over all physical atoms. -/

@[expose] public section

namespace Sarkozy.RecordInduction.Selected.Repair

open Filter Finset Function Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor
  Sarkozy.MainAnchor Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.PaperFrame Sarkozy.Functional
  Sarkozy.DensityChain Sarkozy.DensityChain2 Sarkozy.Comparison Sarkozy.Structured
  Sarkozy.FourierArithmetic Sarkozy.EnvelopeInputs Sarkozy.EnvelopeEnergiesPaper
  Sarkozy.TheoremC Sarkozy.BracketEnergy Sarkozy.IndexSupport Sarkozy.RecordInduction.BlockClosing

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  {I : PrefixFamily hW hMR hFour A} {G : Refinement I.toFamily} {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (prefixOnly G) d)

local notation "D" => productionData H
local notation "blocks" => paperAtomMap blockMap
local notation "M₀" => modulus paperPr paperH
local notation "X₀" => Fintype.card (ResidueSpace (blockModulus paperM0 blocks))
local notation "PI" => FiniteLaw.uniform PhysicalQueryIndices

/-- The actual factor selected by matching on a random interval, or by wrapping on a fixed one. -/
noncomputable def intervalIncrement (left : Bool) (choice : IntervalChoice) (L : ℕ) (b : ScaleAtom L) :=
  match choice with
  | some _ => TheoremCBlock.Structured.wrapInc D L b
  | none => if left then TheoremCBlock.Structured.envIncL D L b else TheoremCBlock.Structured.envIncR D L b

/-- The corresponding scalar from the published price families. -/
noncomputable def intervalIncrementPrice (left : Bool) (choice : IntervalChoice) (L : ℕ) (b : ScaleAtom L) :=
  match choice with
  | some _ => TheoremCBlock.Structured.wrapPrice D L b
  | none => if left then TheoremCBlock.Structured.envPriceL D L b else TheoremCBlock.Structured.envPriceR D L b

/-- Squarefree conductor contribution of an atom to the large-product test. -/
noncomputable def productionConductor (L : ℕ) (b : ScaleAtom L) : ℝ :=
  (atomQ blocks paperTail paperPP paperEP L b : ℕ)

/-- The allowed reserved-record selections whose union with the changed sites exceeds the cutoff. -/
noncomputable def largeReservedChoices (L : ℕ) (f : ScaleAtom L → Bool) :=
  (validChoices f).filter (fun g =>
    ((blockScale * L : ℕ) : ℝ)^stageTau < ∏ b, if (f b || g b) then productionConductor L b else 1)

private theorem intervalRankin (L : ℕ) (left : Bool) (choice : IntervalChoice) :
    ∏ b, ∑ x, ∑ y, termWeight D L (intervalIncrement H left choice L) b x y *
      (if (x || y) then productionConductor L b ^ ((1:ℝ)/4) else 1) ≤ Real.exp (2 * (productionData H).SM.bound) := by
  have ha : 0 ≤ decay := by norm_num [decay]
  have hs := hselF_of_parity D (prefix_pairwise (paper_pairwise L))
    (parity_blockPaperStandingAt _ decay ha recordIndex) (hsel_blockPaperStandingAt _ decay ha recordIndex) L
  apply prod_termWeight_rankin_le D L ha _ (intervalIncrementPrice H left choice L) _
    (fun _ => Nat.cast_nonneg _)
  · intro b
    cases choice with
    | some p => exact wrapInc_price_le D L b (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hs b)
    | none => cases left
              · exact envIncR_price_le D L b (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hs b)
              · exact envIncL_price_le D L b (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hs b)
  · exact fun b => recLaw_price_le D L b (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hs b)
  · cases choice with
    | some p => exact hW_fix_of_summable D L
    | none => cases left
              · exact hW_envR_of_summable D L
              · exact hW_envL_of_summable D L

set_option linter.constructorNameAsVariable false in
/-- All pre-bracket terms with large conductor, summed over both the changed and the reserved
selections. The bound holds at every sufficiently large scale for every set of integers. -/
theorem production_large_energy_sum :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ L : ℕ in atTop, ∀ (B : Finset ℤ) (u : Chamber → reservedCut.Half)
      (left : Bool) (choice : IntervalChoice),
      (∑ f, ∑ g ∈ largeReservedChoices L f,
        physicalQueryLaw.expect (fun j => (PI).expect
          (productionEnergy H L B (BracketEnergy.termLaw D L (intervalIncrement H left choice L) f g) u choice j))) ≤
        c * (L:ℝ)^(-cancellationDecay) * density (blockScale*L) B := by
  classical
  let hc := index_coprime_block D
  let ε : ℝ := 1 / 2000
  obtain ⟨Ce,hCe,he⟩ := env_term_lp (a := decay) (m₀ := paperM0) (blk := blocks) (p := paperTail)
    (E := Chamber) hc ε (by norm_num [ε])
  obtain ⟨Cf,hCf,hf⟩ := fix_term_lp (a := decay) (m₀ := paperM0) (blk := blocks) (p := paperTail)
    (E := Chamber) hc ε (by norm_num [ε])
  let C := max Ce Cf
  have hC : 0 ≤ C := hCe.le.trans (le_max_left ..)
  let c := (M₀ : ℝ)^72 * ((X₀ : ℝ)^72 * C * blockScale) * Real.exp (2*(productionData H).SM.bound)
  refine ⟨c, by dsimp only [c]; positivity, ?_⟩
  have hm : 1 ≤ M₀ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  filter_upwards [eventually_scaleConditions blockScale M₀ 1 1 0 0
    (by norm_num [blockScale]) hm le_rfl,eventually_ge_atTop 1] with L hsc hL
  intro B u left choice
  let G := termWeight D L (intervalIncrement H left choice L)
  let Z (x : ℝ) := (M₀ : ℝ)^72 * ((X₀ : ℝ)^72 * x * paperCutoff (blockScale*L)^ε *
    ((blockScale:ℝ) * density (blockScale*L) B))
  have hmono : Monotone Z := by
    intro x y h
    dsimp only [Z]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h (pow_nonneg (Nat.cast_nonneg _) _)) (Real.rpow_nonneg
        (Real.rpow_nonneg (Nat.cast_nonneg _) _) _)) (mul_nonneg (Nat.cast_nonneg _) (density_nonneg _ _)))
      (pow_nonneg (Nat.cast_nonneg _) _)
  have hZ : 0 ≤ Z C := LargeSums.lpB_nonneg hL B hC
  have hE (f g : ScaleAtom L → Bool) :
      physicalQueryLaw.expect (fun j => (PI).expect (productionEnergy H L B
        (BracketEnergy.termLaw D L (intervalIncrement H left choice L) f g) u choice j)) ≤
        (∏ b, G b (f b) (g b)) * Z C := by
    apply LargeSums.expect_le_of_weight_ne_zero
    intro j hj
    have hG : 0 ≤ ∏ b, G b (f b) (g b) := prod_nonneg fun b _ => termWeight_nonneg ..
    cases choice with
    | none =>
      have hQ (b) : IsPositiveRecord (intervalIncrement H left none L b) := by
        cases left
        · exact isPositiveRecord_envIncR D L b
        · exact isPositiveRecord_envIncL D L b
      exact (he D paper_pairwise (intervalIncrement H left none) u (A := B) hsc hL hm
        ((productionData H).S.p_prime L) ((productionData H).S.p_inj L) dvd_rfl hQ j
        (fun e h0 => hj (queryLaw_weight_eq_zero D j e h0)) f g).trans
        (mul_le_mul_of_nonneg_left (hmono (le_max_left ..)) hG)
    | some p =>
      rcases p with ⟨S,t⟩
      exact (hf D paper_pairwise u t (A := B) hsc hL hm
        ((productionData H).S.p_prime L) ((productionData H).S.p_inj L) dvd_rfl S j f g).trans
        (mul_le_mul_of_nonneg_left (hmono (le_max_right ..)) hG)
  have hr := sum_choice_large_le G (termWeight_nonneg D L _) (productionConductor L)
    (fun _ => Nat.cast_nonneg _) (LargeSums.stageT_pos L hL) (largeReservedChoices L)
    (fun f g h => by simp only [largeReservedChoices,mem_filter] at h; exact h.2)
  calc _ ≤ ∑ f, ∑ g ∈ largeReservedChoices L f, (∏ b, G b (f b) (g b)) * Z C :=
          sum_le_sum fun f _ => sum_le_sum fun g _ => hE f g
       _ = Z C * ∑ f, ∑ g ∈ largeReservedChoices L f, ∏ b, G b (f b) (g b) := by
          simp_rw [← sum_mul]; ring
       _ ≤ _ := (mul_le_mul_of_nonneg_left hr hZ).trans (by
          simpa only [one_mul] using LargeSums.final_le (nT := 1) (M0 := (M₀ : ℝ)) (X := (X₀ : ℝ))
            hL zero_le_one hC (density_nonneg _ B) (intervalRankin H L left choice))

end Sarkozy.RecordInduction.Selected.Repair
