module

public import Supplement.PhysicalProductionSelectedPrice
public import Sarkozy.DensityChain2.Folded
public import Sarkozy.ThetaOne.Main

/-! Pre-bracket term energies at the selected density exponent. Both interval conventions use the
actual reference off the active sites. The density comparison and restoration supply the error
before any summation over choices. -/

@[expose] public section

namespace Sarkozy.RecordInduction.Selected.Repair

open Filter Finset Function Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor
  Sarkozy.MainAnchor Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.PaperFrame Sarkozy.Functional
  Sarkozy.DensityChain Sarkozy.DensityChain2 Sarkozy.Comparison Sarkozy.Structured
  Sarkozy.FourierArithmetic Sarkozy.EnvelopeInputs Sarkozy.EnvelopeEnergiesPaper
  Sarkozy.TheoremC Sarkozy.BracketEnergy Sarkozy.IndexSupport Sarkozy.RecordInduction.BlockClosing
  Sarkozy.RecordInduction.Production
open scoped Topology

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  {I : PrefixFamily hW hMR hFour A} {G : Refinement I.toFamily} {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (prefixOnly G) d)

local notation "D" => productionData H
local notation "blocks" => paperAtomMap blockMap
local notation "mods" => crtModuli paperM0 blocks paperTail
local notation "M₀" => modulus paperPr paperH
local notation "Qc" => cliqueConstant paperM0 paperEP
local notation "depths" => Chamber → QueryDepth paperPr paperH
local notation "PI" => FiniteLaw.uniform PhysicalQueryIndices

abbrev IntervalChoice := Option (Finset Chamber × ZMod blockScale)

/-- The expected conductor cost for random intervals or for the specified fixed intervals. -/
noncomputable def intervalPrice : IntervalChoice → ℝ
  | none => paperRIAt decay ^ Fintype.card Chamber
  | some (S,_) => ((blockScale : ℝ) ^ (params.densityExponent / 36) * paperRIAt decay) ^ S.card

/-- The multilinear energy itself, before expanding the reserved Gram bracket. -/
noncomputable def productionEnergy (L : ℕ) (B : Finset ℤ)
    (Λ : ∀ b : ScaleAtom L, TheoremCBlock.AtomMeasure paperM0 blocks paperTail L b)
    (u : Chamber → reservedCut.Half) (choice : IntervalChoice)
    (j : depths) (ω : PhysicalQueryIndices) : ℝ :=
  let hc := index_coprime_block D
  let inputs := match choice with
    | none => revealedInputCRT blocks hc D L B j
    | some (S,t) => revealedSlot j (wrapInputCRT blocks hc L B S t)
  |multilinearIntegral (tensorLaw (crtLaws blocks (prefix_pairwise (paper_pairwise L)) L Λ))
    (pairInputs u u inputs inputs (unchangedInput (mods L) (paperCutoff (blockScale * L)) B L) ω ω)|

/-- Total variation of the actual selected factors in a single term. -/
noncomputable def selectionVariation (L : ℕ) (Es : Finset (ScaleAtom L))
    (Λ : ∀ b : ScaleAtom L, TheoremCBlock.AtomMeasure paperM0 blocks paperTail L b) : ℝ :=
  ∏ b : {b // b ∈ Es}, ∑ x, |lawDensity (Λ b.1) x|

theorem average_slot_energy {J Ω : Type} [Fintype J] [Fintype Ω] (P : FiniteLaw J) (R : FiniteLaw Ω)
    {en pr : J → Ω → ℝ} {V a Y e M : ℝ} (hV : 0 ≤ V) (ha : 0 ≤ a) (hY : 0 ≤ Y)
    (h : ∀ j, P.weight j ≠ 0 → ∀ ω, en j ω ≤ V * (a * pr j ω * Y + e))
    (hm : P.expect (fun j => R.expect (pr j)) ≤ M) :
    P.expect (fun j => R.expect (en j)) ≤ V * (a * M * Y + e) := by
  have h₀ := expect_le_of_support P _ _ (fun j hj => R.expect_mono (h j hj))
  simp only [FiniteLaw.expect_const_mul, FiniteLaw.expect_add, FiniteLaw.expect_mul_const,
    FiniteLaw.expect_const] at h₀
  exact h₀.trans (mul_le_mul_of_nonneg_left (add_le_add_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm ha) hY) _) hV)

/-- Small selections of positive records with the selected mixed moment satisfy the two
physical interval estimates with one density-linear, variation-weighted error. -/
theorem production_small_from_moments :
    ∃ c : ℝ, 0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y (fun L B =>
      ∀ (Es : Finset (ScaleAtom L)) (Λ : ∀ b : ScaleAtom L, TheoremCBlock.AtomMeasure paperM0 blocks paperTail L b),
      Es.Nonempty → (∀ b ∈ Es, IsPositiveRecord (Λ b)) →
      (∀ b ∈ Es, ∀ hv : 0 < totalVariation (lawDensity (Λ b)), MixedLpBound (variationLaw _ hv) (72/params.densityExponent) 1) →
      (∀ b ∉ Es, Λ b = (productionData H).R.law paperTail L b) →
      (∏ b, ((if b ∈ Es then atomQ blocks paperTail paperPP paperEP L b else 1 : ℕ) : ℝ)) ≤
          ((blockScale * L : ℕ) : ℝ) ^ stageTau →
      ∀ (u : Chamber → reservedCut.Half), Injective u → ∀ choice : IntervalChoice,
      physicalQueryLaw.expect (fun j => (PI).expect (productionEnergy H L B Λ u choice j)) ≤
        selectionVariation L Es Λ *
          ((1 + scaleU blockScale M₀ Qc stageTau L) *
            (((stepR (mods L) Es 1 : ℕ) : ℝ) ^ decay * intervalPrice choice) * (productionData H).Y L B +
            c * (L : ℝ) ^ (-(1/250 : ℝ)) * density (blockScale*L) B)) := by
  classical
  obtain ⟨c₁,c₇₁,h₁,h₇₁,hdc⟩ := density_dc_block' (1/100 : ℝ) (by norm_num)
  let c := dcConstant (prefixConductor (m₀ := paperM0) blocks (productionData H).R.P5) AnalyticStage.γ M₀
    (Fintype.card (ResidueSpace (blockModulus paperM0 blocks))) c₁ c₇₁
  refine ⟨c, dcConstant_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _) h₁.le h₇₁.le, ?_⟩
  have hk : 1 ≤ blockScale := by norm_num [blockScale]
  have hm : 1 ≤ M₀ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have hcl : 1 ≤ Qc := Nat.one_le_iff_ne_zero.mpr (prod_ne_zero_iff.mpr fun _ _ => NeZero.ne _)
  filter_upwards [eventually_scaleConditions blockScale M₀ Qc 1 0 0 hk hm hcl,
    eventually_ge_atTop 2] with L hsc hL
  intro C hC hind B hB hY Es Λ hn hΛ hmix hoff hsmall u hu choice
  have hleast : IsLeastCounterexample (productionData H).Y decay params.densityExponent C L B :=
    ⟨hB,hY,fun k h₁ h₂ => hind k h₁ h₂⟩
  have hθ : 0 < params.densityExponent := by norm_num [params]
  have hθ₂ : 2 * (params.densityExponent / 72) ≤ 1 := by norm_num [params]
  have hα := hleast.density_pos hθ.ne' (dataY_empty D L).le
  have hYpos : 0 ≤ (productionData H).Y L B := le_trans (mul_nonneg (mul_nonneg (zero_le_one.trans hC)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (Real.rpow_nonneg (density_nonneg _ _) _)) hleast.lower.le
  have hmod := (moduli_paper D paper_pairwise paperEP_parity (Qcl := Qc) le_rfl L _ Es).resolve_right
    (not_lt_of_ge hsmall)
  obtain ⟨q,cl,hDE,hq,hcl',hcl₀,hclQ,hco,hqN⟩ := hmod
  have hne := prod_ne_one_of_nonempty (mods L) (two_le_crtModuli (productionData H).S.m₀_eq (productionData H).S.pp_prime
    (productionData H).S.ep_pos (ThetaOne.paperAtomMap_paperBlockOf_surjective PaperNumbers.paperCell) (productionData H).S.p_prime L) hn
  have hcop (j : depths) (e : Chamber) :
      (revealedModulus blockScale paperPr paperH (j e)).Coprime (∏ i ∈ Es, mods L i) :=
    Nat.Coprime.prod_right fun i _ => Nat.Coprime.coprime_dvd_left (revealedModulus_dvd (j e))
      (hcopM_of_data D L i)
  have hV : 0 ≤ selectionVariation L Es Λ := prod_nonneg fun b _ => sum_nonneg fun _ _ => abs_nonneg _
  have huL : 0 ≤ 1 + scaleU blockScale M₀ Qc stageTau L := by linarith [scaleU_nonneg blockScale M₀ Qc stageTau L]
  have hS : (1/100 : ℝ)/20 - AnalyticStage.γ/40 ≤ -(1/250:ℝ) := by norm_num [AnalyticStage.γ]
  let hc := index_coprime_block D
  cases choice with
  | none =>
    apply average_slot_energy physicalQueryLaw (PI) hV huL hYpos (pr := fun j ω => slotMeanPrice (mods L) Es L B (envSlots hc u L j ω))
    · intro j hj ω
      have hJ (e) (hz : (j e none : ℕ) = 0) : False := hj (queryLaw_weight_eq_zero D j e hz)
      exact env_fold_chain_paper hc hdc D paper_pairwise hleast hθ hθ₂ (by norm_num [decay])
        (zero_le_one.trans hC) hL hsc hm dvd_rfl Λ Es hoff hΛ hne hDE hq hcl' hcl₀ hclQ hco hqN
        j hJ ω u id (by norm_num : 0 ≤ (1/250:ℝ)) hS hmix
    · have h := physicalQueryLaw.expect_mono (slotMeanPrice_uniform_depth (mods L) Es hc u hu (by omega) B hB.1 hα hcop)
      rwa [FiniteLaw.expect_const_mul,physicalUniformMoment] at h
  | some p =>
    rcases p with ⟨S,t⟩
    apply average_slot_energy physicalQueryLaw (PI) hV huL hYpos (pr := fun j ω => slotMeanPrice (mods L) Es L B (fixSlots hc u L S t j ω))
    · intro j _ ω
      exact fix_fold_chain_paper hc hdc D paper_pairwise hleast hθ hθ₂ (by norm_num [decay])
        (zero_le_one.trans hC) hL hsc hm dvd_rfl Λ Es hoff hΛ hne hDE hq hcl' hcl₀ hclQ hco hqN
        S t j ω u id (by norm_num : 0 ≤ (1/250:ℝ)) hS hmix
    · have h := physicalQueryLaw.expect_mono (slotMeanPrice_fixed_depth (mods L) Es hc u hu (by omega) B hB.1 hα hcop S t)
      rwa [FiniteLaw.expect_const_mul,physicalFixedMoment] at h

/-- For every small nonempty selection of upper blocks and twelve-query tail primes, the actual
matching and wrapping energies obey the selected induction, with uniform constants and an
error proportional to the variation of the selected factors and to the density. -/
theorem production_small_energies :
    ∃ c : ℝ, 0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y (fun L B =>
      ∀ (Es : Finset (ScaleAtom L)) (Λ : ∀ b : ScaleAtom L, TheoremCBlock.AtomMeasure paperM0 blocks paperTail L b),
      Es.Nonempty → (∀ b ∈ Es, upperOrTail L b) → (∀ b ∈ Es, productionChangeAt H L b (Λ b)) →
      (∀ b ∉ Es, Λ b = (productionData H).R.law paperTail L b) →
      (∏ b, ((if b ∈ Es then atomQ blocks paperTail paperPP paperEP L b else 1 : ℕ) : ℝ)) ≤
          ((blockScale * L : ℕ) : ℝ) ^ stageTau →
      ∀ (u : Chamber → reservedCut.Half), Injective u → ∀ choice : IntervalChoice,
      physicalQueryLaw.expect (fun j => (PI).expect (productionEnergy H L B Λ u choice j)) ≤
        selectionVariation L Es Λ *
          ((1 + scaleU blockScale M₀ Qc stageTau L) *
            (((stepR (mods L) Es 1 : ℕ) : ℝ) ^ decay * intervalPrice choice) * (productionData H).Y L B +
            c * (L : ℝ) ^ (-(1/250 : ℝ)) * density (blockScale*L) B)) := by
  obtain ⟨c,hc,h⟩ := production_small_from_moments H
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with L hL
  intro C hC hind B hB hY Es Λ hn hsite hchange hoff hsmall u hu choice
  have hΛ (b) (hb : b ∈ Es) : IsPositiveRecord (Λ b) := by
    rcases hchange b hb with he | he | he
    · rw [he]; exact isPositiveRecord_wrapInc D L b
    · rw [he]; exact isPositiveRecord_envIncL D L b
    · rw [he]; exact isPositiveRecord_envIncR D L b
  have hmix (b) (hb : b ∈ Es) : ∀ hv : 0 < totalVariation (lawDensity (Λ b)),
      MixedLpBound (variationLaw _ hv) (72 / params.densityExponent) 1 := by
    rcases hsite b hb with ⟨j,rfl⟩ | ⟨β,rfl⟩
    · exact production_tail_moments H L j _ (hchange _ hb)
    · exact production_upper_moments H L β _ (hchange _ hb)
  exact hL C hC hind B hB hY Es Λ hn hΛ hmix hoff hsmall u hu choice

end Sarkozy.RecordInduction.Selected.Repair
