module

public import Supplement.RecordInduction
public import Sarkozy.JointClosing.Allocation

/-!
# The physical block comparison at the published density exponent

All robust estimates in this module use the least counterexamples for
`RecordInduction.params`. The block scale, cancellation exponent, and price
exponent agree with the block construction. The fixed-interval cost uses
the published density exponent.
-/

@[expose] public section

open Filter Finset Function
open scoped Topology BigOperators Matrix

namespace Sarkozy.RecordInduction.BlockClosing

open Sarkozy.TheoremC Sarkozy.TheoremCBlock Sarkozy.BlockFrame
open Sarkozy.FourierArithmetic Sarkozy.Functional Sarkozy.IndexSupport Sarkozy.Comparison
  Sarkozy.PaperFrame Sarkozy.RecordExpansion Sarkozy.RecordExpansion.Choice
open Sarkozy.TheoremCBlock.ComparisonData

section Local

variable {Atom : ℕ → Type} [∀ L, Fintype (Atom L)] [∀ L, DecidableEq (Atom L)]
  {Xb : ∀ L, Atom L → Type} [∀ L b, Fintype (Xb L b)] [∀ L b, DecidableEq (Xb L b)]

/-- **`lem:record:first-stage`, robust form** (the field `firstStage` of
`ClosingEstimates`, with `εfirst L = ε(L) L₀`). Step 1 is (R2) of (CP1) at `ϑ₀` and
(CP2)(a); Step 2 is the summation of `lem:sharp-first` over the tagged differences of
(CP2)(b), with the per-term bounds `hterm` (`K = (1 + ε(L)) Y`) and the aggregate remainder
`hr` as hypotheses. The totals at every scale are at most the totals `P`, `dT`, `vT`. -/
private theorem firstStage_estimate (ϑ₀ : ReflectionCut Slot)
    (μ ρ lam : ∀ L b, ((Slot → Xb L b) → ℝ) →ₗ[ℝ] ℝ) (F : ∀ L, Finset ℤ → (∀ b, Xb L b) → ℝ)
    (hμ : ∀ L b, ϑ₀.Positive (μ L b)) (hρ : ∀ L b, ϑ₀.Below (μ L b) (ρ L b))
    {I : ∀ L, Atom L → Type} [∀ L b, Fintype (I L b)] [∀ L b, DecidableEq (I L b)]
    (δ : ∀ L b, I L b → ((Slot → Xb L b) → ℝ) →ₗ[ℝ] ℝ)
    (hlam : ∀ L b, lam L b = ρ L b + ∑ i, δ L b i)
    {Tag : Type} [Fintype Tag] [DecidableEq Tag] (tag : ∀ L b, I L b → Tag)
    (d v : ∀ L b, I L b → ℝ) (hd : ∀ L b i, 0 ≤ d L b i) (hv : ∀ L b i, 0 ≤ v L b i)
    (pv : ∀ L, Atom L → ℝ) (hpv : ∀ L b, 0 ≤ pv L b)
    {P : ℝ} {dT vT : Tag → ℝ} (hP : ∀ L, ∑ b, pv L b ≤ P)
    (hdT : ∀ L j, tagTotal (tag L) (d L) j ≤ dT j)
    (hvT : ∀ L j, tagTotal (tag L) (v L) j ≤ vT j)
    (ε : ℕ → ℝ) (hε0 : ∀ L, 0 ≤ ε L)
    (r : ∀ L, Finset ℤ → (∀ b, Option (I L b)) → ℝ) (c : ℝ)
    (hterm : Param.AtCounterexamples params (energyFirst μ F) fun L A =>
      ∀ σ, σ ≠ (fun _ => none) → ∀ j, 1 ≤ countVec (tag L) σ j →
        |diagonalIntegral (tensorLaw (fun b => (σ b).elim (ρ L b) (δ L b))) (F L A)| ≤
          (1 + ε L) * energyFirst μ F L A * tagWeight (tag L) (d L) (v L) (pv L) j σ +
            r L A σ)
    (hr : Param.AtCounterexamples params (energyFirst μ F) fun L A =>
      ∑ σ ∈ univ.filter (fun σ : (∀ b, Option (I L b)) => σ ≠ fun _ => none), r L A σ ≤
        remainder c L A) :
    Param.AtCounterexamples params (energyFirst μ F) fun L A =>
      (1 - firstStageCost P dT vT - ε L * firstStageCost P dT vT) * energyFirst μ F L A -
          remainder c L A ≤ energyFirst lam F L A := by
  filter_upwards [hterm, hr] with L hterm' hr'
  intro C hC hind A hA hcounter
  have hY : 0 ≤ energyFirst μ F L A := (Param.counterexample_pos params hC hcounter).le
  have hK : 0 ≤ (1 + ε L) * energyFirst μ F L A :=
    mul_nonneg (by linarith [hε0 L]) hY
  -- Steps 1 and 2 at the scale `L`
  have hmain := first_stage_lower_bound ϑ₀ (μ L) (ρ L) (hμ L) (hρ L) (δ L) (F L A) (tag L)
    (hd L) (hv L) (hpv L) hK (r L A) (hterm' C hC hind A hA hcounter)
  have hlamL : (fun b => ρ L b + ∑ i, δ L b i) = lam L := funext fun b => (hlam L b).symm
  rw [hlamL, ← energyFirst_eq_diagonalIntegral, ← energyFirst_eq_diagonalIntegral] at hmain
  -- the cost at the scale `L` is at most `L₀`
  have hdL : ∀ j, 0 ≤ tagTotal (tag L) (d L) j := tagTotal_nonneg (tag L) (hd L)
  have hvL : ∀ j, 0 ≤ tagTotal (tag L) (v L) j := tagTotal_nonneg (tag L) (hv L)
  have hcost : Real.exp (∑ b, pv L b) * tagSeries (tagTotal (tag L) (d L)) (tagTotal (tag L)
      (v L)) ≤
      firstStageCost P dT vT :=
    mul_le_mul (Real.exp_le_exp.mpr (hP L)) (tagSeries_mono hdL hvL (hdT L) (hvT L))
      (tagSeries_nonneg hdL hvL) (Real.exp_pos P).le
  have hKcost := mul_le_mul_of_nonneg_left hcost hK
  have hrem := hr' C hC hind A hA hcounter
  have hexpand : (1 - firstStageCost P dT vT - ε L * firstStageCost P dT vT) *
      energyFirst μ F L A = energyFirst μ F L A -
        (1 + ε L) * energyFirst μ F L A * firstStageCost P dT vT := by
    ring
  rw [hexpand]
  have hassoc : (1 + ε L) * energyFirst μ F L A * Real.exp (∑ b, pv L b) *
      tagSeries (tagTotal (tag L) (d L)) (tagTotal (tag L) (v L)) =
      (1 + ε L) * energyFirst μ F L A * (Real.exp (∑ b, pv L b) *
        tagSeries (tagTotal (tag L) (d L)) (tagTotal (tag L) (v L))) := by
    ring
  rw [hassoc] at hmain
  linarith

end Local

section Paper

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] (m₀ : J₀ → ℕ) [∀ i, NeZero (m₀ i)]
  {Bk : Type} [Fintype Bk] [DecidableEq Bk] (blk : J₀ → Bk)
  {J : ℕ → Type} [∀ L, Fintype (J L)] [∀ L, DecidableEq (J L)] (p : ∀ L, J L → ℕ)
  [∀ L j, NeZero (p L j)]
  {P : Type} [Fintype P] [DecidableEq P] (pr h : P → ℕ) [∀ q, NeZero (pr q ^ h q)]
  (hcop : Pairwise (Nat.Coprime on fun q => pr q ^ h q))
  {E : Type} [Fintype E] [DecidableEq E]

/-- **The wrap estimate** (`lem:record:wrap-expansion`, in the robust form of the field
`wrap` of `ClosingEstimates`, for the paper's coupled index, inputs and lift). If at every
least normalized counterexample of every large scale the nonwrapping coupled forms
`I_{ν,𝒮,𝒲}` (`𝒲 ⊊ 𝒮`) are remainders `c_n L^{-σ} α` (`hnon`) and the fully wrapping ones are
at most `(B e^{S+A} x^{|𝒮|} + ε(L)) Y + c_w L^{-σ} α` (`hwrapT`), then
`2^k Y_ν ≤ J_ν + (2^k W + 3^k ε(L)) Y + (4^k c_n + 3^k c_w) L^{-σ} α`, `k = |E|`,
`W = wrapNumber B (S + A) x k`. No sign condition on `B` or `x` is needed for this step. -/
private theorem wrap_estimate (Y : ℕ → Finset ℤ → ℝ) (μ : E → ∀ q, ZMod (pr q ^ h q) → ℝ)
    (hμ : ∀ e q r, 0 ≤ μ e q r) (hμ1 : ∀ e q, ∑ r, μ e q r = 1)
    (t : E → ∀ q, Tails (Chain.residues (pr q) (h q)).depth)
    (hnorm : ∀ e q (l : Fin ((Chain.residues (pr q) (h q)).depth + 1)) f,
      (Chain.residues (pr q) (h q)).diff l *ᵥ f = f →
      (convMatrix (μ e q) *ᵥ f) ⬝ᵥ (convMatrix (μ e q) *ᵥ f) ≤ (t e q).tail l ^ 2 * (f ⬝ᵥ f))
    (u w : E → reservedCut.Half) (hu : Function.Injective u) (hw : Function.Injective w)
    (ν : ∀ L b, ((Slot → BlockLabel m₀ blk p L b) → ℝ) →ₗ[ℝ] ℝ)
    {Bf SA x : ℝ} (εw : ℕ → ℝ) (hεw0 : ∀ L, 0 ≤ εw L)
    {cn cw : ℝ} (hcn : 0 ≤ cn) (hcw : 0 ≤ cw)
    (hnon : Param.AtCounterexamples params Y
        fun L A => ∀ S W : Finset E, W ⊆ S → W ≠ S →
      |blockWrapForm m₀ blk p pr h hcop μ u w ν L A S W| ≤ remainder cn L A)
    (hwrapT : Param.AtCounterexamples params Y fun L A => ∀ S : Finset E, S ≠ ∅ →
      |blockWrapForm m₀ blk p pr h hcop μ u w ν L A S S| ≤
        (Bf * Real.exp SA * x ^ S.card + εw L) * Y L A + remainder cw L A) :
    Param.AtCounterexamples params Y fun L A =>
      2 ^ Fintype.card E * energyComparison ν (blockLift m₀ blk p) L A ≤
        signedIndexForm (paperCoupledIndex pr h μ hμ hμ1 t hnorm u w hu hw) ν
            (fun L A e => blockInput m₀ blk p pr h hcop L A e)
            (fun L A e => blockInput m₀ blk p pr h hcop L A e) (blockLift m₀ blk p) L A +
          (2 ^ Fintype.card E * wrapNumber Bf SA x (Fintype.card E) +
              3 ^ Fintype.card E * εw L) * Y L A +
          remainder (4 ^ Fintype.card E * cn + 3 ^ Fintype.card E * cw) L A := by
  filter_upwards [hnon, hwrapT] with L hn hwr
  intro C hC hind A hA hcounter
  have hY : 0 ≤ Y L A := (Param.counterexample_pos params hC hcounter).le
  have hb := block_wrap_bound m₀ blk p pr h hcop μ hμ hμ1 t hnorm u w hu hw ν L A
    (Y := Y L A) (B' := Bf * Real.exp SA) (x := x) (ε := εw L) (r := remainder cn L A)
    (r' := remainder cw L A) hY (hεw0 L) (remainder_nonneg' hcn L A)
    (remainder_nonneg' hcw L A) (hn C hC hind A hA hcounter) (hwr C hC hind A hA hcounter)
  have hW : 2 ^ Fintype.card E * wrapNumber Bf SA x (Fintype.card E) * Y L A =
      Bf * Real.exp SA * ((2 + x) ^ Fintype.card E - 2 ^ Fintype.card E) * Y L A := by
    rw [two_pow_mul_wrapNumber]
  have hrem : remainder (4 ^ Fintype.card E * cn + 3 ^ Fintype.card E * cw) L A =
      4 ^ Fintype.card E * remainder cn L A + 3 ^ Fintype.card E * remainder cw L A := by
    unfold remainder
    ring
  have h1 := neg_abs_le (signedIndexForm (paperCoupledIndex pr h μ hμ hμ1 t hnorm u w hu hw) ν
      (fun L A e => blockInput m₀ blk p pr h hcop L A e)
      (fun L A e => blockInput m₀ blk p pr h hcop L A e) (blockLift m₀ blk p) L A -
      2 ^ Fintype.card E * energyComparison ν (blockLift m₀ blk p) L A)
  rw [hrem]
  have hexp : (2 ^ Fintype.card E * wrapNumber Bf SA x (Fintype.card E) +
        3 ^ Fintype.card E * εw L) * Y L A =
      2 ^ Fintype.card E * wrapNumber Bf SA x (Fintype.card E) * Y L A +
        3 ^ Fintype.card E * εw L * Y L A := by ring
  rw [hexp, hW]
  linarith

end Paper

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {m₀ : J₀ → ℕ} [∀ i, NeZero (m₀ i)]
  {Bk : Type} [Fintype Bk] [DecidableEq Bk] {blk : J₀ → Bk}
  {J : ℕ → Type} [∀ L, Fintype (J L)] [∀ L, DecidableEq (J L)] {p : ∀ L, J L → ℕ}
  [∀ L j, NeZero (p L j)]
  {P : Type} [Fintype P] [DecidableEq P] {pr h : P → ℕ} [∀ q, NeZero (pr q ^ h q)]
  {E : Type} [Fintype E] [DecidableEq E]
variable (D : TheoremCBlock.ComparisonData decay m₀ blk p pr h E)

/-- **The terms of the tagged sharp-first expansion** (`lem:sharp-first`, used for Step 2
of `lem:record:first-stage`), robustly: for every nonempty choice `σ` of record
differences and every tag `j` present in `σ`,
`|Y_σ| ≤ (1 + o(1)) Y wt_j(σ) + r_σ`, with a density-linear total remainder.
At the published density exponent, the two folded energies in
`lem:record:folded-energy` use the selected laws and protected-packet estimates
of `prop:density:production`. -/
def SharpFirstTerms : Prop :=
  ∃ ε : ℕ → ℝ, (∀ L, 0 ≤ ε L) ∧ Tendsto ε atTop (𝓝 0) ∧ ∃ c : ℝ, 0 ≤ c ∧
    ∃ r : ∀ L, Finset ℤ → (∀ b, Option (D.FS.Ib L b)) → ℝ,
      Param.AtCounterexamples params D.Y (fun L A => ∀ σ, σ ≠ (fun _ => none) → ∀ j,
        1 ≤ countVec (D.FS.tag L) σ j →
        |diagonalIntegral (tensorLaw (fun b => (σ b).elim (D.FS.ρ L b)
            (fun i => D.FS.κ' L b i - D.FS.κ L b i))) (blockLift m₀ blk p L A)| ≤
          (1 + ε L) * D.Y L A *
            tagWeight (D.FS.tag L) (D.FS.dprice L) (D.FS.vprice L) (D.FS.pvar L) j σ +
            r L A σ) ∧
      Param.AtCounterexamples params D.Y (fun L A =>
        ∑ σ ∈ univ.filter (fun σ : (∀ b, Option (D.FS.Ib L b)) => σ ≠ fun _ => none),
          r L A σ ≤ remainder c L A)

variable (hcop : Pairwise (Nat.Coprime on fun q => pr q ^ h q))


/-- **Cancellation of the nonwrapping terms** (`lem:record:wrap-expansion`, nonwrapping
terms): every coupled form `I_{ν,𝒮,𝒲}` with a nonwrapping active query (`𝒲 ⊊ 𝒮`) is a
density-linear remainder. In the paper this is `lem:record:density-can` applied to each
product component of `ν`, with coefficients at most `2^k 𝔳_ν e^{P+S}`. -/
def NonwrappingCancellation : Prop :=
  ∃ cn : ℝ, 0 ≤ cn ∧ Param.AtCounterexamples params D.Y
      (fun L A => ∀ S W : Finset E, W ⊆ S → W ≠ S →
    |blockWrapForm m₀ blk p pr h hcop D.S.index.μ D.S.Q.u D.S.Q.w D.CL.ν L A S W| ≤
        remainder cn L A)

/-- **The fully wrapping terms** (`lem:record:wrap-expansion`, wrapping terms):
`|I_{ν,𝒮,𝒮}| ≤ (B e^{S+A} (R_I K^{2θ/d−1})^{|𝒮|} + o(1)) Y`, robustly. In the paper:
`lem:record:common-mean`(b) for the residue coupling with the brackets of (CP3), (CP4)
added up. At the sharp exponent, `prop:density:production` supplies the selected-law
input for the fixed intervals in `lem:envelope-energy`, with `T_Q = S + A`. -/
def WrappingTerms : Prop :=
  ∃ εw : ℕ → ℝ, (∀ L, 0 ≤ εw L) ∧ Tendsto εw atTop (𝓝 0) ∧ ∃ cw : ℝ, 0 ≤ cw ∧
    Param.AtCounterexamples params D.Y (fun L A => ∀ S : Finset E, S ≠ ∅ →
      |blockWrapForm m₀ blk p pr h hcop D.S.index.μ D.S.Q.u D.S.Q.w D.CL.ν L A S S| ≤
        (D.B * Real.exp (D.CL.S + D.CL.A) * (D.S.index.R_I * wrapFactor) ^ S.card + εw L) * D.Y L A +
          remainder cw L A)

/-- **The envelope energies** (`lem:envelope-energy` with `𝒮 = ℰ_k`, uniform intervals and
`Q_𝔟 = M_{s,𝔟} − Ñ_𝔟` of (CP6)): `V_L, V_R ≤ (B e^T R_I^k + o(1)) Y`, robustly.
Its sharp specialization uses `prop:density:production` for these selected laws. -/
def EnvelopeEnergies : Prop :=
  ∃ εenv : ℕ → ℝ, Tendsto εenv atTop (𝓝 0) ∧ ∃ cenv : ℝ, 0 ≤ cenv ∧
    Param.AtCounterexamples params D.Y (fun L A =>
      inclusionEnergyL D.index D.ME.ML (fun L A e => blockInput m₀ blk p pr h hcop L A e)
          (blockLift m₀ blk p) L A ≤
        (D.B * Real.exp D.ME.T * D.S.index.R_I ^ Fintype.card E + εenv L) * D.Y L A +
          remainder cenv L A) ∧
    Param.AtCounterexamples params D.Y (fun L A =>
      inclusionEnergyR D.index D.ME.MR (fun L A e => blockInput m₀ blk p pr h hcop L A e)
          (blockLift m₀ blk p) L A ≤
        (D.B * Real.exp D.ME.T * D.S.index.R_I ^ Fintype.card E + εenv L) * D.Y L A +
          remainder cenv L A)

/-- The cost of one active query at a fixed interval. -/
noncomputable def fixedIntervalFactor : ℝ :=
  (blockScale : ℝ) ^ (params.densityExponent / 36) * D.S.index.R_I

/-- **`lem:envelope-energy` at fixed intervals** (`κ_e = K`) for `M_𝔟 = Ñ_𝔟 + Q_𝔟`,
`Q_𝔟 = ∑_t (π̃^s D^s + π̃^a D^a)` of total price `T_Q ≤ S + A` (`wrapEnvelope_price`), robustly:
for every nonempty `𝒮`, `V'_L(𝒮), V'_R(𝒮) ≤ (B e^{S+A} (K^{2θ/d} R_I)^{|𝒮|} + o(1)) Y`. -/
def FixedIntervalEnvelopeEnergies : Prop :=
  ∃ εf : ℕ → ℝ, (∀ L, 0 ≤ εf L) ∧ Tendsto εf atTop (𝓝 0) ∧ ∃ cf : ℝ, 0 ≤ cf ∧
    Param.AtCounterexamples params D.Y (fun L A => ∀ S : Finset E, S ≠ ∅ →
      D.wrapInclusionEnergyL hcop S L A ≤
          (D.B * Real.exp (D.CL.S + D.CL.A) * (fixedIntervalFactor D) ^ S.card + εf L) * D.Y L A +
            remainder cf L A ∧
      D.wrapInclusionEnergyR hcop S L A ≤
          (D.B * Real.exp (D.CL.S + D.CL.A) * (fixedIntervalFactor D) ^ S.card + εf L) * D.Y L A +
            remainder cf L A)

omit [DecidableEq P] in
/-- `K^{-1} · K^{2θ/d} R_I = R_I K^{2θ/d − 1}`, the ratio of `W`. -/
theorem inv_card_mul_fixedIntervalFactor :
    (Fintype.card (ZMod blockScale) : ℝ)⁻¹ * (fixedIntervalFactor D) = (D.S.index.R_I * wrapFactor) := by
  have hK : (blockScale : ℝ) ≠ 0 := by norm_num [blockScale]
  unfold fixedIntervalFactor wrapFactor
  rw [show (-1 + params.densityExponent / 36) = params.densityExponent / 36 - 1 by ring]
  rw [ZMod.card, Real.rpow_sub_one hK]
  field_simp

/-- **The wrapping terms from the fixed-interval envelope energies**:
`lem:record:common-mean`(b) (`abs_wrapForm_le`), the bracket of `M_𝔟` (`wrapEnvelope_bracket`)
and `lem:envelope-energy` at fixed intervals give the hypothesis `WrappingTerms` of Theorem C,
with the same relative error and remainder constant. -/
theorem wrappingTerms_of_envelope (hf : FixedIntervalEnvelopeEnergies D hcop) :
    WrappingTerms D hcop := by
  obtain ⟨εf, hεf0, hεf, cf, hcf, hV⟩ := hf
  refine ⟨εf, hεf0, hεf, cf, hcf, ?_⟩
  filter_upwards [hV] with L hL
  intro C hC hind A hA hcounter S hS
  obtain ⟨hVL, hVR⟩ := hL C hC hind A hA hcounter S hS
  have hY0 : 0 ≤ D.Y L A := (Param.counterexample_pos params hC hcounter).le
  have hF0 : 0 ≤ (fixedIntervalFactor D) :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) D.S.index.hR_I
  have hr0 : 0 ≤ remainder cf L A := remainder_nonneg' hcf L A
  have hBd0 : 0 ≤ (D.B * Real.exp (D.CL.S + D.CL.A) * (fixedIntervalFactor D) ^ S.card + εf L) *
      D.Y L A + remainder cf L A := by
    have := D.B_nonneg
    have := hεf0 L
    positivity
  have hab := abs_wrapForm_le m₀ blk p pr h hcop D.S.index.μ D.S.index.hμ D.S.index.hμ1 D.S.index.t
    D.S.index.hnorm D.S.Q.u D.S.Q.w D.CL.ν D.wrapEnvelope D.wrapEnvelope_bracket L A S
  have hsq : Real.sqrt (D.wrapInclusionEnergyL hcop S L A) *
      Real.sqrt (D.wrapInclusionEnergyR hcop S L A) ≤
      (D.B * Real.exp (D.CL.S + D.CL.A) * (fixedIntervalFactor D) ^ S.card + εf L) * D.Y L A +
        remainder cf L A := by
    calc Real.sqrt (D.wrapInclusionEnergyL hcop S L A) *
          Real.sqrt (D.wrapInclusionEnergyR hcop S L A)
        ≤ Real.sqrt ((D.B * Real.exp (D.CL.S + D.CL.A) * (fixedIntervalFactor D) ^ S.card + εf L) *
              D.Y L A + remainder cf L A) *
            Real.sqrt ((D.B * Real.exp (D.CL.S + D.CL.A) * (fixedIntervalFactor D) ^ S.card +
              εf L) * D.Y L A + remainder cf L A) :=
          mul_le_mul (Real.sqrt_le_sqrt hVL) (Real.sqrt_le_sqrt hVR) (Real.sqrt_nonneg _)
            (Real.sqrt_nonneg _)
      _ = _ := Real.mul_self_sqrt hBd0
  have hk0 : 0 ≤ (Fintype.card (ZMod blockScale) : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hk1 : (Fintype.card (ZMod blockScale) : ℝ)⁻¹ ≤ 1 := by
    apply inv_le_one_of_one_le₀
    exact_mod_cast Fintype.card_pos
  have hkS : ((Fintype.card (ZMod blockScale) : ℝ)⁻¹) ^ S.card ≤ 1 := pow_le_one₀ hk0 hk1
  have hkS0 : 0 ≤ ((Fintype.card (ZMod blockScale) : ℝ)⁻¹) ^ S.card := pow_nonneg hk0 _
  calc |blockWrapForm m₀ blk p pr h hcop D.S.index.μ D.S.Q.u D.S.Q.w D.CL.ν L A S S|
      ≤ ((Fintype.card (ZMod blockScale) : ℝ)⁻¹) ^ S.card *
          (Real.sqrt (D.wrapInclusionEnergyL hcop S L A) *
            Real.sqrt (D.wrapInclusionEnergyR hcop S L A)) := hab
    _ ≤ ((Fintype.card (ZMod blockScale) : ℝ)⁻¹) ^ S.card *
          ((D.B * Real.exp (D.CL.S + D.CL.A) * (fixedIntervalFactor D) ^ S.card + εf L) * D.Y L A +
            remainder cf L A) := mul_le_mul_of_nonneg_left hsq hkS0
    _ = D.B * Real.exp (D.CL.S + D.CL.A) *
            ((Fintype.card (ZMod blockScale) : ℝ)⁻¹ * (fixedIntervalFactor D)) ^ S.card * D.Y L A +
          ((Fintype.card (ZMod blockScale) : ℝ)⁻¹) ^ S.card *
              (εf L * D.Y L A + remainder cf L A) := by
        rw [mul_pow]
        ring
    _ ≤ (D.B * Real.exp (D.CL.S + D.CL.A) * (D.S.index.R_I * wrapFactor) ^ S.card + εf L) * D.Y L A +
          remainder cf L A := by
        rw [inv_card_mul_fixedIntervalFactor D]
        have h1 : ((Fintype.card (ZMod blockScale) : ℝ)⁻¹) ^ S.card *
            (εf L * D.Y L A + remainder cf L A) ≤ εf L * D.Y L A + remainder cf L A :=
          mul_le_of_le_one_left (add_nonneg (mul_nonneg (hεf0 L) hY0) hr0) hkS
        linarith

/-- On every sufficiently large admissible set, each term with a nonwrapping
active query is a density-linear remainder. The estimate is uniform in the
active and wrapping subsets. -/
theorem nonwrapping_at_admissible
    (hDC : TheoremCBlock.DensityCancellation m₀ blk p pr h D.R.P5 D.S.pp D.S.ep) :
    ∃ cn : ℝ, 0 ≤ cn ∧ ∀ᶠ L : ℕ in atTop, ∀ A : Finset ℤ, Admissible (blockScale * L) A →
      ∀ S W : Finset E, W ⊆ S → W ≠ S →
        |blockWrapForm m₀ blk p pr h hcop D.S.index.μ D.S.Q.u D.S.Q.w D.CL.ν L A S W| ≤
          remainder cn L A := by
  obtain ⟨Ccan, hCcan, Lstar, hDC⟩ := hDC
  let Cν := D.CL.vfac * Real.exp (D.FS.P + D.CL.S)
  have hCν := D.coefficient_bound (show 0 ≤ decay by norm_num [decay])
  have hCν0 : 0 ≤ Cν := le_trans (prod_nonneg fun b _ => sum_nonneg fun i _ =>
    mul_nonneg (abs_nonneg _) (D.CL.cmass_pos 0 b i).le) (hCν 0)
  refine ⟨Cν * (2 * Ccan), mul_nonneg hCν0 (by positivity), ?_⟩
  filter_upwards [eventually_ge_atTop Lstar] with L hL
  intro A hA S W hWS hne
  obtain ⟨e, heS, heW⟩ :=
    Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hWS, hne⟩)
  rw [remainder_mul]
  have hrem0 : 0 ≤ remainder (2 * Ccan) L A := remainder_nonneg (by positivity) L A
  have hB0 : 0 ≤ Cν * remainder (2 * Ccan) L A := mul_nonneg hCν0 hrem0
  -- the coupled transition is substochastic
  have hfac : ∀ e' : E,
      (∀ x y, 0 ≤ (if e' ∈ W then
          piKron (coordTransitionWith blockScale pr h (wrapShift blockScale) (D.S.index.μ e'))
        else if e' ∈ S then
          piKron (coordTransitionWith blockScale pr h (nowrapShift blockScale) (D.S.index.μ e'))
        else meanMatrix (∀ j, CoordSpace blockScale pr h j)) x y) ∧
      ∀ x, ∑ y, (if e' ∈ W then
          piKron (coordTransitionWith blockScale pr h (wrapShift blockScale) (D.S.index.μ e'))
        else if e' ∈ S then
          piKron (coordTransitionWith blockScale pr h (nowrapShift blockScale) (D.S.index.μ e'))
        else meanMatrix (∀ j, CoordSpace blockScale pr h j)) x y ≤ 1 := by
    intro e'
    split_ifs
    · exact coordTransitionWith_substochastic pr h (wrapShift_substochastic blockScale)
        (D.S.index.hμ e') (D.S.index.hμ1 e')
    · exact coordTransitionWith_substochastic pr h (nowrapShift_substochastic blockScale)
        (D.S.index.hμ e') (D.S.index.hμ1 e')
    · exact meanMatrix_substochastic _
  have hK := piKron_substochastic _ (fun e' => (hfac e').1) (fun e' => (hfac e').2)
  -- the bound at one pair of indices charged by the coupled transition
  have hbound : ∀ ω η : E → ∀ j, CoordSpace blockScale pr h j,
      piKron (fun e' => if e' ∈ W then
          piKron (coordTransitionWith blockScale pr h (wrapShift blockScale) (D.S.index.μ e'))
        else if e' ∈ S then
          piKron (coordTransitionWith blockScale pr h (nowrapShift blockScale) (D.S.index.μ e'))
        else meanMatrix (∀ j, CoordSpace blockScale pr h j)) ω η ≠ 0 →
      |reservedCut.form (tensorLaw (D.CL.ν L))
          (productHalf D.S.Q.u (fun e => blockInput m₀ blk p pr h hcop L A e)
              (blockLift m₀ blk p L A) ω)
          (productHalf D.S.Q.w (fun e => blockInput m₀ blk p pr h hcop L A e)
              (blockLift m₀ blk p L A) η)| ≤
        Cν * remainder (2 * Ccan) L A := by
    intro ω η hk
    have he := (prod_ne_zero_iff.mp hk) e (mem_univ e)
    beta_reduce at he
    rw [ite_eq_right heW, ite_eq_left heS] at he
    obtain ⟨hb, hη, hr⟩ := nowrap_support pr h he
    set r : ∀ q, ZMod (pr q ^ h q) := fun q => η e (some q) - ω e (some q) with hrdef
    have hrsq : ∀ q, IsNonvanishingSquareCoord (pr q) (h q) (r q) :=
      fun q => D.S.index.hsq e q _ (hr q)
    have hst : D.S.Q.source e ≠ D.S.Q.target e := by
      intro heq
      have h1 : D.S.Q.source e ∈ reservedCut.half := (D.S.Q.u e).2
      have h2 : D.S.Q.target e ∉ reservedCut.half := reservedCut.flip_not_mem (D.S.Q.w e).2
      exact h2 (heq ▸ h1)
    rw [form_productHalf _ D.S.Q.hu D.S.Q.hw]
    have hcomp := abs_multilinear_le_components (fun b i => D.CL.cc L b i * D.CL.cmass L b i)
      (D.CL.claw L)
      (pairInputs D.S.Q.u D.S.Q.w (fun e => blockInput m₀ blk p pr h hcop L A e)
        (fun e => blockInput m₀ blk p pr h hcop L A e) (blockLift m₀ blk p L A) ω η)
      (M := remainder (2 * Ccan) L A) (fun σ => by
        refine hDC L hL A hA (fun b => D.CL.claw L b (σ b)) (fun b => D.CL.unif L b (σ b))
          (D.S.Q.source e) (D.S.Q.target e) hst
          (fun j hj => (D.CL.mixing L j (σ (Sum.inr j)) hj).2 e)
          (fun b _ z hz => D.CL.accept L b (σ b) z hz e)
          ((crtEquiv blockScale pr h hcop).symm (ω e)).1
          ((crtEquiv blockScale pr h hcop).symm (ω e)).2
          ((ZMod.prodEquivPi (fun q => pr q ^ h q) hcop).symm r) hb
          (isNonvanishingSquareClass_crt pr h hcop D.S.pr_prime D.S.pr_inj D.S.h_two r hrsq)
          _ ?_ ?_ ?_
        · show pairInputs D.S.Q.u D.S.Q.w _ _ _ ω η ((D.S.Q.u e : Slot)) = _
          rw [pairInputs_plus, halfInput_source D.S.Q.hu]
          rfl
        · show pairInputs D.S.Q.u D.S.Q.w _ _ _ ω η (reservedCut.flip (D.S.Q.w e : Slot)) = _
          rw [pairInputs_minus, halfInput_source D.S.Q.hw, TheoremCBlock.atomInput_eq_indexInputAt, hη,
            crtEquiv_symm_nextIndex]
        · intro w' _ _
          rcases pairInputs_cases D.S.Q.u D.S.Q.w (fun e => blockInput m₀ blk p pr h hcop L A e)
              (fun e => blockInput m₀ blk p pr h hcop L A e) (blockLift m₀ blk p L A) ω η w' with
            h1 | ⟨e', h1⟩ | ⟨e', h1⟩
          · exact Or.inl h1
          · exact Or.inr ⟨(crtEquiv blockScale pr h hcop).symm (ω e'), h1⟩
          · exact Or.inr ⟨(crtEquiv blockScale pr h hcop).symm (η e'), h1⟩)
    refine hcomp.trans (mul_le_mul_of_nonneg_right ?_ hrem0)
    have habs : ∀ b, ∑ i, |D.CL.cc L b i * D.CL.cmass L b i| =
        ∑ i, |D.CL.cc L b i| * D.CL.cmass L b i := fun b =>
      sum_congr rfl fun i _ => by rw [abs_mul, abs_of_pos (D.CL.cmass_pos L b i)]
    simp only [habs]
    exact hCν L
  -- assemble: the expectation over the indices and the sum over the coupled indices
  unfold blockWrapForm
  apply FiniteLaw.abs_expect_le_const
  intro ω
  have hact : act (piKron (fun e' => if e' ∈ W then
          piKron (coordTransitionWith blockScale pr h (wrapShift blockScale) (D.S.index.μ e'))
        else if e' ∈ S then
          piKron (coordTransitionWith blockScale pr h (nowrapShift blockScale) (D.S.index.μ e'))
        else meanMatrix (∀ j, CoordSpace blockScale pr h j)))
        (productHalf D.S.Q.w (fun e => blockInput m₀ blk p pr h hcop L A e)
            (blockLift m₀ blk p L A)) ω =
      ∑ η, (piKron (fun e' => if e' ∈ W then
          piKron (coordTransitionWith blockScale pr h (wrapShift blockScale) (D.S.index.μ e'))
        else if e' ∈ S then
          piKron (coordTransitionWith blockScale pr h (nowrapShift blockScale) (D.S.index.μ e'))
        else meanMatrix (∀ j, CoordSpace blockScale pr h j)) ω η) •
        productHalf D.S.Q.w (fun e => blockInput m₀ blk p pr h hcop L A e)
            (blockLift m₀ blk p L A) η := by
    funext a
    simp only [act, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hact, ← cutBilin_apply, map_sum]
  simp only [map_smul, cutBilin_apply, smul_eq_mul]
  calc |∑ η, _ * _| ≤ ∑ η : E → ∀ j, CoordSpace blockScale pr h j, |_ * _| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ η : E → ∀ j, CoordSpace blockScale pr h j,
          piKron (fun e' => if e' ∈ W then
            piKron (coordTransitionWith blockScale pr h (wrapShift blockScale) (D.S.index.μ e'))
          else if e' ∈ S then
            piKron (coordTransitionWith blockScale pr h (nowrapShift blockScale) (D.S.index.μ e'))
          else meanMatrix (∀ j, CoordSpace blockScale pr h j)) ω η *
            (Cν * remainder (2 * Ccan) L A) := by
        apply sum_le_sum
        intro η _
        rw [abs_mul, abs_of_nonneg (hK.1 ω η)]
        by_cases hk : piKron (fun e' => if e' ∈ W then
            piKron (coordTransitionWith blockScale pr h (wrapShift blockScale) (D.S.index.μ e'))
          else if e' ∈ S then
            piKron (coordTransitionWith blockScale pr h (nowrapShift blockScale) (D.S.index.μ e'))
          else meanMatrix (∀ j, CoordSpace blockScale pr h j)) ω η = 0
        · rw [hk, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left (hbound ω η hk) (hK.1 ω η)
    _ = (∑ η : E → ∀ j, CoordSpace blockScale pr h j,
          piKron (fun e' => if e' ∈ W then
            piKron (coordTransitionWith blockScale pr h (wrapShift blockScale) (D.S.index.μ e'))
          else if e' ∈ S then
            piKron (coordTransitionWith blockScale pr h (nowrapShift blockScale) (D.S.index.μ e'))
          else meanMatrix (∀ j, CoordSpace blockScale pr h j)) ω η) *
            (Cν * remainder (2 * Ccan) L A) := by rw [sum_mul]
    _ ≤ 1 * (Cν * remainder (2 * Ccan) L A) := mul_le_mul_of_nonneg_right (hK.2 ω) hB0
    _ = Cν * remainder (2 * Ccan) L A := one_mul _

/-- The cancellation theorem applies at the published density exponent. -/
theorem nonwrapping_of_densityCancellation
    (hDC : TheoremCBlock.DensityCancellation m₀ blk p pr h D.R.P5 D.S.pp D.S.ep) :
    NonwrappingCancellation D hcop := by
  obtain ⟨cn, hcn, h⟩ := nonwrapping_at_admissible D hcop hDC
  refine ⟨cn, hcn, ?_⟩
  filter_upwards [h] with L hL
  exact fun _ _ _ A hA _ => hL A hA

/-- **The joint comparison-and-mean bound** (`cor:joint-closing`, its displayed hypothesis, with
`k = |E|` queries): robustly,
`(2^k − 1)(Y_λ − Y_ν) − ½(e_L + e_R) ≤ (2^k H − 1 + o(1)) Y`, with `Y_λ`, `Y_ν` the energies of the
first stage and of the comparison law and `e_s = Q_{⊗M_s}(X̄, X̄)` the mean energies of the
envelopes of (CP6). It is exactly the `joint` field of `Param.ClosingEstimates`. -/
def JointBound (D : TheoremCBlock.ComparisonData decay m₀ blk p pr h E) (H : ℝ) : Prop :=
  ∃ εj : ℕ → ℝ, Tendsto εj atTop (𝓝 0) ∧ ∃ cj : ℝ, 0 ≤ cj ∧
    Param.AtCounterexamples params D.Y fun L A =>
      (2 ^ Fintype.card E - 1) * (energyFirst D.FS.lam (blockLift m₀ blk p) L A -
          energyComparison D.CL.ν (blockLift m₀ blk p) L A) -
        (energyMean (blockLift m₀ blk p) D.ME.ML L A +
          energyMean (blockLift m₀ blk p) D.ME.MR L A) / 2 ≤
      (2 ^ Fintype.card E * H - 1 + εj L) * D.Y L A + remainder cj L A

/-- **A joint allocation on labelled diagonals** (`cor:joint-closing`, the combination step of
`prop:joint-middle-mean` and `prop:joint-upper-mean`), with joint constant `H`. The four conditions keep the comparison and mean prices on the same diagonal. -/
structure JointAllocation (D : TheoremCBlock.ComparisonData decay m₀ blk p pr h E) (H : ℝ) where
  /-- The labelled diagonals shared by the comparison and the mean expansions. -/
  ι : ℕ → Type
  [ιFintype : ∀ L, Fintype (ι L)]
  /-- Their energies `Z_i = Y_{D_i}` at a counterexample. -/
  Z : ∀ L, Finset ℤ → ι L → ℝ
  /-- Comparison coefficients `c_i`, mean coefficients `b_i`. -/
  c : ∀ L, ι L → ℝ
  b : ∀ L, ι L → ℝ
  /-- The comparison constant `κ` of the parts on no shared diagonal, and the separate mean credit
  `m₁` (one-block credits). -/
  κ : ℝ
  m₁ : ℝ
  /-- (J1) The comparison loss at energy level. -/
  comparison : ∃ ε₁ : ℕ → ℝ, Tendsto ε₁ atTop (𝓝 0) ∧ ∃ c₁ : ℝ, 0 ≤ c₁ ∧
    Param.AtCounterexamples params D.Y fun L A =>
      (2 ^ Fintype.card E - 1) * (energyFirst D.FS.lam (blockLift m₀ blk p) L A -
          energyComparison D.CL.ν (blockLift m₀ blk p) L A) ≤
        ∑ i, c L i * Z L A i + (κ + ε₁ L) * D.Y L A + remainder c₁ L A
  /-- (J2) The mean energies at energy level. -/
  mean : ∃ ε₂ : ℕ → ℝ, Tendsto ε₂ atTop (𝓝 0) ∧ ∃ c₂ : ℝ, 0 ≤ c₂ ∧
    Param.AtCounterexamples params D.Y fun L A =>
      (m₁ - ε₂ L) * D.Y L A + ∑ i, b L i * Z L A i - remainder c₂ L A ≤
        (energyMean (blockLift m₀ blk p) D.ME.ML L A +
          energyMean (blockLift m₀ blk p) D.ME.MR L A) / 2
  /-- The upper prices `u_i` and the error weights `v_i` of the shared diagonals. -/
  u : ∀ L, ι L → ℝ
  v : ∀ L, ι L → ℝ
  /-- (J3) The upper prices, robustly, with residual-weighted remainders. -/
  upper : ∃ ε₃ : ℕ → ℝ, (∀ L, 0 ≤ ε₃ L) ∧ Tendsto ε₃ atTop (𝓝 0) ∧ ∃ V c₃ : ℝ, 0 ≤ c₃ ∧
    (∀ L, ∑ i, (c L i - b L i) * v L i ≤ V) ∧ ∃ r : ∀ L, Finset ℤ → ι L → ℝ,
    Param.AtCounterexamples params D.Y (fun L A =>
      ∀ i, Z L A i ≤ (u L i + ε₃ L * v L i) * D.Y L A + r L A i) ∧
    Param.AtCounterexamples params D.Y (fun L A =>
      ∑ i, (c L i - b L i) * r L A i ≤ remainder c₃ L A)
  /-- (J4) The residual coefficients are nonnegative. -/
  resid_nonneg : ∀ L i, b L i ≤ c L i
  /-- (J4) The evaluated residual series closes with the joint constant `H`. -/
  gate : ∀ L, κ + ∑ i, (c L i - b L i) * u L i ≤ 2 ^ Fintype.card E * H - 1 + m₁

attribute [instance] JointAllocation.ιFintype

private theorem remainder_add (c₁ c₂ : ℝ) (L : ℕ) (A : Finset ℤ) :
    remainder (c₁ + c₂) L A = remainder c₁ L A + remainder c₂ L A := by
  unfold remainder
  ring

omit [DecidableEq P] in
/-- **The joint bound from a joint allocation** (`cor:joint-closing`): combine the comparison and
mean coefficients on each labelled diagonal first, then bound the nonnegative residuals
`(c_i − b_i) Z_i` by the upper prices. -/
theorem JointAllocation.jointBound {D : TheoremCBlock.ComparisonData decay m₀ blk p pr h E} {H : ℝ}
    (JA : JointAllocation D H) : JointBound D H := by
  obtain ⟨ε₁, hε₁, c₁, hc₁, h1⟩ := JA.comparison
  obtain ⟨ε₂, hε₂, c₂, hc₂, h2⟩ := JA.mean
  obtain ⟨ε₃, hε₃0, hε₃, V, c₃, hc₃, hV, r, h3, h3r⟩ := JA.upper
  refine ⟨fun L => ε₁ L + ε₂ L + ε₃ L * V, ?_, c₁ + c₂ + c₃, by positivity, ?_⟩
  · have := (hε₁.add hε₂).add (hε₃.mul_const V)
    simpa only [add_zero, zero_mul] using this
  · unfold Param.AtCounterexamples at h1 h2 h3 h3r ⊢
    filter_upwards [h1, h2, h3, h3r] with L hL1 hL2 hL3 hL3r
    intro C hC hk A hAd hY
    have hYpos := Param.counterexample_pos params hC hY
    have e1 := hL1 C hC hk A hAd hY
    have e2 := hL2 C hC hk A hAd hY
    have e3 := hL3 C hC hk A hAd hY
    have e3r := hL3r C hC hk A hAd hY
    -- the residual series
    have hres : ∑ i, (JA.c L i - JA.b L i) * JA.Z L A i ≤
        (∑ i, (JA.c L i - JA.b L i) * JA.u L i) * D.Y L A +
          ε₃ L * (∑ i, (JA.c L i - JA.b L i) * JA.v L i) * D.Y L A +
          ∑ i, (JA.c L i - JA.b L i) * r L A i := by
      have hterm : ∀ i, (JA.c L i - JA.b L i) * JA.Z L A i ≤
          (JA.c L i - JA.b L i) * JA.u L i * D.Y L A +
            ε₃ L * ((JA.c L i - JA.b L i) * JA.v L i) * D.Y L A +
            (JA.c L i - JA.b L i) * r L A i := by
        intro i
        have hcb : 0 ≤ JA.c L i - JA.b L i := sub_nonneg.mpr (JA.resid_nonneg L i)
        have := mul_le_mul_of_nonneg_left (e3 i) hcb
        nlinarith
      calc _ ≤ ∑ i, ((JA.c L i - JA.b L i) * JA.u L i * D.Y L A +
            ε₃ L * ((JA.c L i - JA.b L i) * JA.v L i) * D.Y L A +
            (JA.c L i - JA.b L i) * r L A i) := sum_le_sum fun i _ => hterm i
        _ = _ := by
          rw [sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, ← mul_sum]
    have hsplit : ∑ i, JA.c L i * JA.Z L A i - ∑ i, JA.b L i * JA.Z L A i =
        ∑ i, (JA.c L i - JA.b L i) * JA.Z L A i := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    have hgate := mul_le_mul_of_nonneg_right (JA.gate L) hYpos.le
    have hVY := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hV L) (hε₃0 L)) hYpos.le
    rw [remainder_add, remainder_add]
    nlinarith

/-- At the sharp counterexamples, sum the tagged first-stage expansion, bound
the fixed-interval forms, sum the wrap expansion, and combine the comparison
and mean coefficients on each shared diagonal. The bracket and the two input
mean identities supply the frame. -/
theorem closingEstimates {H : ℝ} (JA : JointAllocation D H)
    (hSF : SharpFirstTerms D)
    (hDC : TheoremCBlock.DensityCancellation m₀ blk p pr h D.R.P5 D.S.pp D.S.ep)
    (hfix : FixedIntervalEnvelopeEnergies D hcop) (henv : EnvelopeEnergies D hcop) :
    Nonempty (Param.ClosingEstimates params D.Y (Fintype.card E) D.L₀ D.Jc
      (wrapNumber D.B (D.CL.S + D.CL.A) (D.S.index.R_I * wrapFactor) (Fintype.card E)) H) := by
  obtain ⟨εj, hεj, cj, hcj, hjoint⟩ := JA.jointBound
  obtain ⟨εs, hεs0, hεs, cs, hcs, rs, htermS, hrS⟩ := hSF
  obtain ⟨cn, hcn, hnon⟩ := nonwrapping_of_densityCancellation D hcop hDC
  obtain ⟨εw, hεw0, hεw, cw, hcw, hwrapT⟩ := wrappingTerms_of_envelope D hcop hfix
  obtain ⟨εenv, hεenv, cenv, hcenv, henvL, henvR⟩ := henv
  -- first stage
  have hfirst := firstStage_estimate (Atom := BlockAtom Bk J)
      (Xb := BlockLabel m₀ blk p) D.FS.ϑ₀
    (D.R.law p) D.FS.ρ D.FS.lam (blockLift m₀ blk p) (fun L b => D.law_positive D.FS.ϑ₀_family L b)
    (fun L b => D.rho_below L b) (fun L b i => D.FS.κ' L b i - D.FS.κ L b i) (fun L b => rfl)
    D.FS.tag D.FS.dprice D.FS.vprice (fun L b i => D.dprice_nonneg L b i)
    (fun L b i => D.vprice_nonneg L b i) D.FS.pvar (fun L b => D.pvar_nonneg L b)
    D.FS.P_total D.FS.dT_total D.FS.vT_total εs hεs0 rs cs htermS hrS
  -- wrap
  have hwrap := wrap_estimate m₀ blk p pr h hcop D.Y D.S.index.μ D.S.index.hμ D.S.index.hμ1
    D.S.index.t D.S.index.hnorm D.S.Q.u D.S.Q.w D.S.Q.hu D.S.Q.hw D.CL.ν
    (Bf := D.B) (SA := D.CL.S + D.CL.A) (x := (D.S.index.R_I * wrapFactor)) εw hεw0 hcn hcw hnon hwrapT
  -- envelopes
  have hJc := D.two_pow_mul_Jc
  have henvL' : Param.AtCounterexamples params D.Y fun L A =>
      inclusionEnergyL D.index D.ME.ML (fun L A e => blockInput m₀ blk p pr h hcop L A e)
          (blockLift m₀ blk p) L A ≤
        (2 ^ Fintype.card E * D.Jc + εenv L) * D.Y L A + remainder cenv L A := by
    rw [hJc]
    exact henvL
  have henvR' : Param.AtCounterexamples params D.Y fun L A =>
      inclusionEnergyR D.index D.ME.MR (fun L A e => blockInput m₀ blk p pr h hcop L A e)
          (blockLift m₀ blk p) L A ≤
        (2 ^ Fintype.card E * D.Jc + εenv L) * D.Y L A + remainder cenv L A := by
    rw [hJc]
    exact henvR
  exact ⟨Param.ClosingEstimates.ofConcrete
      params D.index D.FS.lam D.ME.ML D.CL.ν D.ME.MR
    (fun L A e => blockInput m₀ blk p pr h hcop L A e)
        (fun L A e => blockInput m₀ blk p pr h hcop L A e)
    (blockLift m₀ blk p) D.ME.bracket (fun L A e y => expect_blockInput m₀ blk p pr h hcop L A e y)
    (fun L A e y => expect_blockInput m₀ blk p pr h hcop L A e y)
    (fun L => 3 ^ Fintype.card E * εw L) εenv (fun L => εs L * D.L₀) εj
    (4 ^ Fintype.card E * cn + 3 ^ Fintype.card E * cw) cenv cs cj
    (by simpa only [mul_zero] using hεw.const_mul ((3 : ℝ) ^ Fintype.card E)) hεenv
    (firstStage_error_tendsto _ _ _ hεs) hεj
    (by positivity) hcenv hcs hcj hwrap henvL' henvR' hfirst hjoint⟩


/-- Increasing the first-stage, envelope and wrapping allowances preserves a
closing estimate on the same energies and with the same error terms. -/
private noncomputable def enlarge {T : Param.Params} {Y : ℕ → Finset ℤ → ℝ}
    {k : ℕ} {L₀ J₁ W H L₀' J' W' : ℝ}
    (e : Param.ClosingEstimates T Y k L₀ J₁ W H)
    (hL : L₀ ≤ L₀') (hJ : J₁ ≤ J') (hW : W ≤ W') :
    Param.ClosingEstimates T Y k L₀' J' W' H :=
  { e with
    wrap := by
      filter_upwards [e.wrap] with L h
      intro C hC hind A hA hc
      have hY := (Param.counterexample_pos T hC hc).le
      exact (h C hC hind A hA hc).trans (by gcongr)
    envelopeL := by
      filter_upwards [e.envelopeL] with L h
      intro C hC hind A hA hc
      have hY := (Param.counterexample_pos T hC hc).le
      exact (h C hC hind A hA hc).trans (by gcongr)
    envelopeR := by
      filter_upwards [e.envelopeR] with L h
      intro C hC hind A hA hc
      have hY := (Param.counterexample_pos T hC hc).le
      exact (h C hC hind A hA hc).trans (by gcongr)
    firstStage := by
      filter_upwards [e.firstStage] with L h
      intro C hC hind A hA hc
      have hY := (Param.counterexample_pos T hC hc).le
      exact le_trans (by gcongr) (h C hC hind A hA hc) }

omit [DecidableEq P] in
/-- The physical comparison prices can be upper bounds in the primitive ledger.
The interval cost uses `wrapFactor` at the published density exponent. -/
private theorem costs_le {l : PrimitiveLedger} (hcard : Fintype.card E = 6)
    (hB : D.B ≤ l.B) (hT : D.ME.T ≤ l.T) (hR : D.S.index.R_I ≤ l.R_I)
    (hSA : D.CL.S + D.CL.A ≤ l.S + l.A) :
    D.Jc ≤ l.J ∧
    wrapNumber D.B (D.CL.S + D.CL.A) (D.S.index.R_I * wrapFactor) 6 ≤ wrapCost l := by
  have hB0 := D.B_nonneg
  have hR0 := D.S.index.hR_I
  have hlB := hB0.trans hB
  constructor
  · unfold TheoremCBlock.ComparisonData.Jc PrimitiveLedger.J
    rw [hcard]
    gcongr
  · unfold wrapNumber wrapCost
    rw [show l.R_I / 2 * wrapFactor = l.R_I * wrapFactor / 2 by ring]
    have hw0 := wrapFactor_pos.le
    have hx : 0 ≤ D.S.index.R_I * wrapFactor / 2 := by positivity
    have hpow : 0 ≤ (1 + D.S.index.R_I * wrapFactor / 2) ^ 6 - 1 :=
      sub_nonneg.mpr (one_le_pow₀ (by linarith))
    gcongr

/-- Closing estimates on the common block energy with the upper prices of the
six-query ledger and the sharp wrapping cost. -/
theorem ledgerClosingEstimates {l : PrimitiveLedger}
    (hcard : Fintype.card E = 6) (hL : D.L₀ ≤ l.L₀)
    (hB : D.B ≤ l.B) (hT : D.ME.T ≤ l.T) (hR : D.S.index.R_I ≤ l.R_I)
    (hSA : D.CL.S + D.CL.A ≤ l.S + l.A)
    (JA : JointAllocation D l.jointConstant) (hSF : SharpFirstTerms D)
    (hDC : TheoremCBlock.DensityCancellation m₀ blk p pr h D.R.P5 D.S.pp D.S.ep)
    (hfix : FixedIntervalEnvelopeEnergies D hcop) (henv : EnvelopeEnergies D hcop)
    : Nonempty (Param.ClosingEstimates params D.Y 6 l.L₀ l.J (wrapCost l) l.jointConstant) := by
  obtain ⟨e⟩ := closingEstimates D hcop JA hSF hDC hfix henv
  rw [hcard] at e
  obtain ⟨hJ, hW⟩ := costs_le D hcard hB hT hR hSA
  exact ⟨enlarge e hL hJ hW⟩

end Sarkozy.RecordInduction.BlockClosing
