module

public import Supplement.ClosingPaper
public import Sarkozy.BracketEnergy.Assembly
public import Sarkozy.TheoremCBlock.StructuredEnvelopeEnergyGlue
public import Sarkozy.EnvelopeInputs.ConductorPrice

/-!
# Conductor-priced envelope energies at the published density exponent

Each hypothesis below bounds the mean absolute contribution of a specified
subset of increments at a depth vector in the support of the physical index.
The tensor expansion sums these bounds over subsets. The conductor moments
are computed using the paper's actual depth tails. At a fixed interval each
active query also costs `K^(θ/36)`, with the density exponent of the published
induction.
-/

@[expose] public section

open Filter Finset Function
open scoped Topology BigOperators

namespace Sarkozy.RecordInduction.BlockClosing

open Sarkozy.CancellationSteps Sarkozy.BlockAnchor Sarkozy.MainAnchor Sarkozy.MainTarget
open Sarkozy.TheoremC Sarkozy.TheoremCBlock Sarkozy.BlockFrame Sarkozy.Comparison
open Sarkozy.IndexSupport Sarkozy.EnvelopeInputs Sarkozy.PaperFrame Sarkozy.Functional
open Sarkozy.FirstStagePaper Sarkozy.GramBracketPaper Sarkozy.PartVLaws

section MeanTerms

variable {Atom : Type} [Fintype Atom] [DecidableEq Atom]
  {X : Atom → Type} [∀ b, Fintype (X b)] [∀ b, DecidableEq (X b)]
  {J Ω : Type} [Fintype J] [Fintype Ω]

/-- The subset estimates of the envelope argument. A signed remainder is
allowed for each depth and subset. Its sum is averaged against the depth law. -/
def MeanTermsAt (PJ : FiniteLaw J) (PΩ : FiniteLaw Ω)
    (N Q : ∀ b, ((Slot → X b) → ℝ) →ₗ[ℝ] ℝ)
    (Z : J → Ω → (reservedCut.Half → ∀ b, X b) → ℝ) (u : Atom → ℝ)
    (price : J → ℝ) (Bz Y rem : ℝ) : Prop :=
  ∃ r : J → (Atom → Bool) → ℝ, (∀ j, PJ.weight j ≠ 0 → ∀ f : Atom → Bool,
    PΩ.expect (fun ω => |reservedCut.form
      (tensorLaw fun b => if f b then Q b else N b) (Z j ω) (Z j ω)|) ≤
      Bz * price j * Y * ∏ b, (if f b then u b else 1) + r j f) ∧
    PJ.expect (fun j => ∑ f, r j f) ≤ rem

/-- Sum the mean subset bounds with the same signed remainder budget. -/
theorem MeanTermsAt.energy_le {PJ : FiniteLaw J} {PΩ : FiniteLaw Ω}
    {N Q : ∀ b, ((Slot → X b) → ℝ) →ₗ[ℝ] ℝ}
    {Z : J → Ω → (reservedCut.Half → ∀ b, X b) → ℝ} {u : Atom → ℝ}
    {price : J → ℝ} {Bz Y rem T M : ℝ} (hterms : MeanTermsAt PJ PΩ N Q Z u price Bz Y rem)
    (hu : ∀ b, 0 ≤ u b) (hB : 0 ≤ Bz) (hY : 0 ≤ Y) (hT : ∑ b, u b ≤ T)
    (hp : ∀ j, 0 ≤ price j) (hm : PJ.expect price ≤ M) :
    PJ.expect (fun j => PΩ.expect (fun ω =>
      reservedCut.form (tensorLaw fun b => N b + Q b) (Z j ω) (Z j ω))) ≤
      Bz * Real.exp T * M * Y + rem := by
  obtain ⟨r, hr, hsum⟩ := hterms
  let excess (j : J) (ω : Ω) (f : Atom → Bool) :=
    |reservedCut.form (tensorLaw fun b => if f b then Q b else N b) (Z j ω) (Z j ω)| -
      Bz * price j * Y * ∏ b, (if f b then u b else 1)
  apply Sarkozy.Structured.inclusion_energy_le_of_terms PJ PΩ N Q Z u hu hB hY hT
    (fun j _ => price j) excess (fun j ω f => by simp [excess]) (fun j _ => hp j)
  · simpa only [FiniteLaw.expect_const] using hm
  · refine (BracketEnergy.expect_le_of_support PJ _ _ ?_).trans hsum
    intro j hj
    rw [FiniteLaw.expect_sum]
    refine sum_le_sum fun f _ => ?_
    dsimp only [excess]
    rw [FiniteLaw.expect_sub, FiniteLaw.expect_const]
    exact sub_le_iff_le_add'.mpr (hr j hj f)

end MeanTerms

variable {Bk : Type} [Fintype Bk] [DecidableEq Bk] {blockOf : PaperJ0 → Bk}
  {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle}
  {spec : ∀ b, PaperBlockSpec blockOf b} {In : FirstStageInputs blockOf}
  {Gi : GramInputs blockOf spec}

local notation "Depths" => Chamber → QueryDepth paperPr paperH
abbrev PhysicalQueryIndices := Chamber → (j : Option PaperP) → CoordSpace blockScale paperPr paperH j
local notation "w" => (decay / 36)

/-- The depth vector of one query, with the interval always revealed and the
published residue-depth tails at all the small primes. -/
noncomputable def physicalDepthLaw (e : Chamber) : FiniteLaw (QueryDepth paperPr paperH) :=
  depthLaw (coordChain blockScale paperPr paperH) (coordTails blockScale paperPr paperH (recordIndex.t e))

/-- Independent depths of the six actual queries. -/
noncomputable def physicalQueryLaw : FiniteLaw Depths := FiniteLaw.pi physicalDepthLaw

theorem physicalQueryMoment (e : Chamber) :
    (physicalDepthLaw e).expect (queryPrice paperPr paperH w) = paperRIAt decay := by
  unfold physicalDepthLaw
  rw [expect_queryPrice paperPr paperH paperPr_prime (fun _ _ he => Subtype.ext he),
    paperRIAt_eq_prod (by norm_num [decay]), ← Finset.prod_coe_sort paperSmallPrimes]
  congr 1

/-- The joint moment factors into six identical one-query moments. -/
theorem physicalUniformMoment :
    physicalQueryLaw.expect (conductorPrice paperPr paperH w) =
      paperRIAt decay ^ Fintype.card Chamber := by
  unfold physicalQueryLaw conductorPrice
  rw [FiniteLaw.expect_pi_product physicalDepthLaw (fun _ j => queryPrice paperPr paperH w j)]
  simp_rw [physicalQueryMoment]
  rw [prod_const, card_univ]

/-- Conductor price for a fixed set of active interval coordinates. -/
noncomputable def fixedConductorPrice (S : Finset Chamber) (j : Depths) : ℝ :=
  ∏ e, if e ∈ S then (blockScale : ℝ) ^ (params.densityExponent / 36) *
    queryPrice paperPr paperH w (j e) else 1

theorem fixedConductorPrice_nonneg (S : Finset Chamber) (j : Depths) :
    0 ≤ fixedConductorPrice S j := by
  refine prod_nonneg fun e _ => ?_
  split_ifs
  · exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (queryPrice_nonneg _ _ _ _)
  · exact zero_le_one

/-- Inactive queries cost one. Every active query contributes exactly
the fixed-interval factor appearing in the closing argument. -/
theorem physicalFixedMoment (S : Finset Chamber) :
    physicalQueryLaw.expect (fixedConductorPrice S) =
      ((blockScale : ℝ) ^ (params.densityExponent / 36) * paperRIAt decay) ^ S.card := by
  unfold physicalQueryLaw fixedConductorPrice
  rw [FiniteLaw.expect_pi_product physicalDepthLaw (fun e j => if e ∈ S then
    (blockScale : ℝ) ^ (params.densityExponent / 36) * queryPrice paperPr paperH w j else 1)]
  calc
    _ = ∏ e : Chamber, if e ∈ S then (blockScale : ℝ) ^ (params.densityExponent / 36) * paperRIAt decay else 1 := by
      refine prod_congr rfl fun e _ => ?_
      by_cases he : e ∈ S
      · simp only [he, ↓reduceIte, FiniteLaw.expect_const_mul, physicalQueryMoment]
      · simp only [he, ↓reduceIte, FiniteLaw.expect_const]
    _ = _ := by rw [prod_ite_mem, univ_inter, prod_const]

variable (F : PhysicalRecords hW hMR hFour spec In Gi)

local notation "D" => F.toData
local notation "hc" => index_coprime_block F.toData
local notation "Iavg" => FiniteLaw.uniform PhysicalQueryIndices

open Sarkozy.TheoremCBlock.Structured (envIncL envIncR envPriceL envPriceR revealL revealR
  envPriceL_nonneg envPriceR_nonneg wrapInc wrapPrice wrapPrice_nonneg)

/-- Mean subset bounds for the matching envelopes on the two sides of the cut. -/
def PhysicalRecords.UniformTerms : Prop :=
  ∃ z : ℕ → ℝ, (∀ L, 0 ≤ z L) ∧ Tendsto z atTop (𝓝 0) ∧ ∃ c : ℝ, 0 ≤ c ∧
    Param.AtCounterexamples params F.toData.Y (fun L A =>
      MeanTermsAt physicalQueryLaw Iavg (F.toData.GB.N L) (envIncL D L) (revealL hc D L A)
        (envPriceL D L) (conductorPrice paperPr paperH w) (F.toData.B + z L) (F.toData.Y L A) (remainder c L A) ∧
      MeanTermsAt physicalQueryLaw Iavg (F.toData.GB.N L) (envIncR D L) (revealR hc D L A)
        (envPriceR D L) (conductorPrice paperPr paperH w) (F.toData.B + z L) (F.toData.Y L A) (remainder c L A))

/-- Mean subset bounds for every nonempty fixed set of active queries, using
the same wrapping increment on the source and target halves. -/
def PhysicalRecords.FixedTerms : Prop :=
  ∃ z : ℕ → ℝ, (∀ L, 0 ≤ z L) ∧ Tendsto z atTop (𝓝 0) ∧ ∃ c : ℝ, 0 ≤ c ∧
    Param.AtCounterexamples params F.toData.Y (fun L A => ∀ S : Finset Chamber, S ≠ ∅ →
      MeanTermsAt physicalQueryLaw Iavg (F.toData.GB.N L) (wrapInc D L)
        (fun j => queryReveal (fun (_ : Chamber) => coordChain blockScale paperPr paperH) j
          (wrapSourceHalf paperM0 (paperAtomMap blockOf) paperTail paperPr paperH hc F.toData.S.Q.u L A S))
        (wrapPrice D L) (fixedConductorPrice S) (F.toData.B + z L) (F.toData.Y L A) (remainder c L A) ∧
      MeanTermsAt physicalQueryLaw Iavg (F.toData.GB.N L) (wrapInc D L)
        (fun j => queryReveal (fun (_ : Chamber) => coordChain blockScale paperPr paperH) j
          (wrapTargetHalf paperM0 (paperAtomMap blockOf) paperTail paperPr paperH hc F.toData.S.Q.w L A S))
        (wrapPrice D L) (fixedConductorPrice S) (F.toData.B + z L) (F.toData.Y L A) (remainder c L A))

/-- The physical term estimates imply both uniform inclusion-energy estimates
at the published counterexamples. The depth moment is computed above. -/
theorem PhysicalRecords.envelopeEnergies (ht : F.UniformTerms) : EnvelopeEnergies D hc := by
  obtain ⟨z, hz, hzt, c, hc₀, ht⟩ := ht
  let M := F.toData.S.index.R_I ^ Fintype.card Chamber
  have hm : physicalQueryLaw.expect (conductorPrice paperPr paperH w) ≤ M := physicalUniformMoment.le
  refine ⟨fun L => z L * Real.exp F.toData.ME.T * M, ?_, c, hc₀, ?_, ?_⟩
  · simpa using (hzt.mul_const (Real.exp F.toData.ME.T)).mul_const M
  · filter_upwards [ht] with L hL
    intro C hC hk A hA hY
    have h := (hL C hC hk A hA hY).1.energy_le (envPriceL_nonneg D L)
      (add_nonneg F.toData.B_nonneg (hz L)) (Param.counterexample_pos params hC hY).le
      (F.toData.ME.TL_total L) (conductorPrice_nonneg paperPr paperH w) hm
    refine h.trans (le_of_eq ?_)
    dsimp only [M]
    ring
  · filter_upwards [ht] with L hL
    intro C hC hk A hA hY
    have h := (hL C hC hk A hA hY).2.energy_le (envPriceR_nonneg D L)
      (add_nonneg F.toData.B_nonneg (hz L)) (Param.counterexample_pos params hC hY).le
      (F.toData.ME.TR_total L) (conductorPrice_nonneg paperPr paperH w) hm
    refine h.trans (le_of_eq ?_)
    dsimp only [M]
    ring

/-- The error is uniform over active sets. The physical moment contributes
one fixed-interval factor for each active query. -/
theorem PhysicalRecords.fixedEnvelopeEnergies (ht : F.FixedTerms) : FixedIntervalEnvelopeEnergies D hc := by
  obtain ⟨z, hz, hzt, c, hc₀, ht⟩ := ht
  let K := fixedIntervalFactor D
  let T := F.toData.CL.S + F.toData.CL.A
  have hK : 0 ≤ K := mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) F.toData.S.index.hR_I
  have hK1 : 0 ≤ 1 + K := by linarith
  let M := (1 + K) ^ Fintype.card Chamber
  refine ⟨fun L => z L * Real.exp T * M,
    fun L => mul_nonneg (mul_nonneg (hz L) (Real.exp_pos _).le) (pow_nonneg hK1 _), ?_, c, hc₀, ?_⟩
  · simpa using (hzt.mul_const (Real.exp T)).mul_const M
  · filter_upwards [ht] with L hL
    intro C hC hk A hA hY S hS
    have hY₀ := (Param.counterexample_pos params hC hY).le
    have hpow : K ^ S.card ≤ M :=
      (pow_le_pow_left₀ hK (by linarith : K ≤ 1 + K) S.card).trans
        (pow_le_pow_right₀ (by linarith : 1 ≤ 1 + K) (card_le_univ S))
    have herr := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow (mul_nonneg (hz L) (Real.exp_pos T).le)) hY₀
    have hsum : (F.toData.B + z L) * Real.exp T * K ^ S.card * F.toData.Y L A + remainder c L A ≤
        (F.toData.B * Real.exp T * K ^ S.card + z L * Real.exp T * M) * F.toData.Y L A + remainder c L A := by
      linarith
    have hm : physicalQueryLaw.expect (fixedConductorPrice S) ≤ K ^ S.card := (physicalFixedMoment S).le
    obtain ⟨hsource, htarget⟩ := hL C hC hk A hA hY S hS
    exact ⟨(hsource.energy_le (wrapPrice_nonneg D L) (add_nonneg F.toData.B_nonneg (hz L)) hY₀
        (F.toData.wrapEnvelope_price L) (fixedConductorPrice_nonneg S) hm).trans hsum,
      (htarget.energy_le (wrapPrice_nonneg D L) (add_nonneg F.toData.B_nonneg (hz L)) hY₀
        (F.toData.wrapEnvelope_price L) (fixedConductorPrice_nonneg S) hm).trans hsum⟩

end Sarkozy.RecordInduction.BlockClosing
