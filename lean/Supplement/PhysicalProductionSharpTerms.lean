module

public import Supplement.PhysicalProductionSharpPrice
public import Supplement.PhysicalProductionSelectedProducts

/-! The signed, two-tag first-stage estimates on the selected physical family. The price
of a whole difference uses its own two folds, and the density error uses its raw variation. -/

@[expose] public section

namespace Sarkozy.RecordInduction.Production

open Finset Function Sarkozy.BlockFrame Sarkozy.TheoremC Sarkozy.Structured Sarkozy.EnvelopeInputs
  Sarkozy.EnvelopeEnergiesPaper Sarkozy.DensityFibre Sarkozy.DensityChain2

theorem recordMoment_of_variation {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    (K : SlotMeasure X) (hp : IsNonneg K) (θ : ℝ) (h : ∀ hμ : 0 < totalVariation (lawDensity K),
      MixedLpBound (variationLaw _ hμ) (72/θ) 1) : RecordMoment K θ := by
  intro hK
  have he : totalVariation (lawDensity K) = mass K := sum_abs_lawDensity_eq_mass K hp
  have hμ := hK.trans_eq he.symm
  exact ⟨variationLaw _ hμ,fun z => by
    change |lawDensity K z| / totalVariation (lawDensity K) = _
    rw [abs_of_nonneg (lawDensity_nonneg_of_isNonneg hp z),he],h hμ⟩

theorem average_price_add {J Ω : Type} [Fintype J] [Fintype Ω] (μ : FiniteLaw J) (ν : FiniteLaw Ω)
    (v p : J → Ω → ℝ) {m w e : ℝ} (hw : 0 ≤ w)
    (h : ∀ j, μ.weight j ≠ 0 → ∀ t, v j t ≤ w*p j t + e)
    (hp : μ.expect (fun j => ν.expect (p j)) ≤ m) :
    μ.expect (fun j => ν.expect (v j)) ≤ w*m+e := by
  have hmean := BracketEnergy.expect_le_of_support μ _ _ (fun j hj => ν.expect_mono (h j hj))
  simp only [FiniteLaw.expect_add,FiniteLaw.expect_const,FiniteLaw.expect_const_mul] at hmean
  exact hmean.trans (add_le_add (mul_le_mul_of_nonneg_left hp hw) (le_refl e))

section Term

variable {a : ℝ} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {m₀ : J₀ → ℕ} [∀ b, NeZero (m₀ b)]
  {Bk : Type} [Fintype Bk] [DecidableEq Bk] {blk : J₀ → Bk}
  {T : ℕ → Type} [∀ L, Fintype (T L)] [∀ L, DecidableEq (T L)]
  {p : ∀ L, T L → ℕ} [∀ L j, NeZero (p L j)]
  {P : Type} [Fintype P] {pr h : P → ℕ} [∀ q, NeZero (pr q ^ h q)]
  {Et : Type} [Fintype Et] [DecidableEq Et]
  (D : TheoremCBlock.ComparisonData a m₀ blk p pr h Et) (L : ℕ)

set_option linter.constructorNameAsVariable false in
/-- Only spectators whose increments occur in the actual selection require moment
bounds. A zero placeholder may fill every other increment of the comparison family. -/
theorem sharp_model_bound_on (Q : ∀ b, TheoremCBlock.AtomMeasure m₀ blk p L b) (hQ : ∀ b, IsNonneg (Q b))
    {θ : ℝ} (hθ : 0 < θ) (M : FirstStageMoments D.FS θ) (hR : ∀ b k, RecordMoment (D.GB.κu L b k) θ)
    (f : BlockAtom Bk T L → Bool) (σ : ∀ b, Option (D.FS.Ib L b)) (t : D.FS.Tag)
    (φ : ∀ b, HPiece D L b) (hφ : ∀ b, hpieceCoef D L f σ t b (φ b) ≠ 0)
    (hsel : ∀ b, f b = true → RecordMoment (Q b) θ)
    (g : Slot → (∀ b, BlockFrame.BlockLabel m₀ blk p L b) → ℝ) {Pr : ℝ} (hp : HFibrePrice D L φ g θ Pr) :
    |multilinearIntegral (tensorLaw (fun b => hpieceK D L Q b (φ b))) g| ≤ (∏ b, hpieceW D L Q b (φ b))*Pr := by
  let Q' := fun b => if f b then Q b else 0
  have hn (b) : IsNonneg (Q' b) := by
    dsimp only [Q']
    split_ifs
    · exact hQ b
    · exact fun _ _ => le_rfl
  have hm (b) : RecordMoment (Q' b) θ := by
    dsimp only [Q']
    split_ifs with hb
    · exact hsel b hb
    · intro h
      exact False.elim ((lt_irrefl (0:ℝ)) h)
  have hh := hterm_coupled_bound D L Q' hn hθ (M.fold L) (M.mom L) (M.mom' L) hR hm φ hφ g hp
  have hKW (b : BlockAtom Bk T L) :
      hpieceK D L Q' b (φ b) = hpieceK D L Q b (φ b) ∧ hpieceW D L Q' b (φ b) = hpieceW D L Q b (φ b) := by
    rcases he : φ b with (_|k) | (⟨k,_|w⟩|u)
    all_goals try exact ⟨rfl,rfl⟩
    have hf : f b = true := by
      by_contra h
      have ht := hφ b
      simp only [he,hpieceCoef,h,and_false,↓reduceIte,ne_self_iff_false] at ht
    dsimp only [hpieceK,hpieceW,Q']
    rw [ite_eq_left hf]
    exact ⟨rfl,rfl⟩
  rw [funext (fun b => (hKW b).1),prod_congr rfl (fun b _ => (hKW b).2)] at hh
  exact hh

end Term
end Sarkozy.RecordInduction.Production

namespace Sarkozy.RecordInduction.Selected.Repair

open Filter Finset Function Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor
  Sarkozy.MainAnchor Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.PaperFrame Sarkozy.Functional
  Sarkozy.DensityChain Sarkozy.DensityChain2 Sarkozy.Comparison Sarkozy.Structured Sarkozy.FirstStagePaper
  Sarkozy.FourierArithmetic Sarkozy.EnvelopeInputs Sarkozy.EnvelopeEnergiesPaper Sarkozy.DensityFibre
  Sarkozy.TheoremC Sarkozy.BracketEnergy Sarkozy.IndexSupport Sarkozy.RecordInduction.BlockClosing
  Sarkozy.RecordInduction.Production Sarkozy.DensityUpgrade Sarkozy.DensityMoments Sarkozy.BlockSpecPaper

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  {I : PrefixFamily hW hMR hFour A} {G : Refinement I.toFamily} {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (prefixOnly G) d)

local notation "D" => productionData H
local notation "blocks" => paperAtomMap blockMap
local notation "mods" => crtModuli paperM0 blocks paperTail
local notation "M₀" => modulus paperPr paperH
local notation "Qc" => cliqueConstant paperM0 paperEP
local notation "PI" => FiniteLaw.uniform PhysicalQueryIndices

/-- The native selected comparison uses the proved two-tag matching-stage moments and
own sharp folds on every middle block. -/
noncomputable def production_stage_moments : FirstStageMoments (productionData H).FS params.densityExponent where
  fold L b := by
    rcases b with (k|b)|j
    · exact fun i => Empty.elim i
    · exact (paperStageMoments_proved hW firstInputs (by norm_num [params]) (by norm_num [params]) (spec A hW) b).fold
    · exact fun i => Empty.elim i
  momA L b := by
    rcases b with (k|b)|j
    · exact fun i => Empty.elim i
    · exact (paperStageMoments_proved hW firstInputs (by norm_num [params]) (by norm_num [params]) (spec A hW) b).momA
    · exact fun i => Empty.elim i
  mom L b := by
    rcases b with (k|b)|j
    · exact fun i => Empty.elim i
    · exact (paperStageMoments_proved hW firstInputs (by norm_num [params]) (by norm_num [params]) (spec A hW) b).mom
    · exact fun i => Empty.elim i
  mom' L b := by
    rcases b with (k|b)|j
    · exact fun i => Empty.elim i
    · exact (paperStageMoments_proved hW firstInputs (by norm_num [params]) (by norm_num [params]) (spec A hW) b).mom'
    · exact fun i => Empty.elim i

theorem productionEnergy_eq_datum (L : ℕ) (B : Finset ℤ) (K : ∀ b, TheoremCBlock.AtomMeasure paperM0 blocks paperTail L b)
    (u : Chamber → reservedCut.Half) (i : IntervalChoice) (j : Chamber → QueryDepth paperPr paperH)
    (hj : physicalQueryLaw.weight j ≠ 0) (ω : PhysicalQueryIndices) :
    productionEnergy H L B K u i j ω =
    |multilinearIntegral (tensorLaw (crtLaws blocks (prefix_pairwise (paper_pairwise L)) L K))
      (fun v => paperForm (mods L) (paperCutoff (blockScale*L)) B (physicalDatum H L u i j ω v))| := by
  let hc := index_coprime_block D
  apply congrArg abs
  apply congrArg
  cases i with
  | none =>
    exact pairInputs_eq_slotDatum (mods L) u (revealedInputCRT blocks hc D L B j)
      (unchangedInput (mods L) (paperCutoff (blockScale*L)) B L) ω (paperCutoff (blockScale*L)) B
      (fun e => envDatum hc L j e (ω e)) (wholeDatum L)
      (fun e => revealedInputCRT_eq_paperForm hc D L B j e (ω e) (fun h => hj (queryLaw_weight_eq_zero D j e h)))
      (unchangedInput_eq_paperForm ..)
  | some it =>
    obtain ⟨S,t⟩ := it
    exact pairInputs_eq_slotDatum (mods L) u (revealedSlot j (wrapInputCRT blocks hc L B S t))
      (unchangedInput (mods L) (paperCutoff (blockScale*L)) B L) ω (paperCutoff (blockScale*L)) B
      (fun e => fixDatum hc L S t j e (ω e)) (wholeDatum L)
      (fun e => revealedSlot_wrapInputCRT_eq_paperForm hc L B S t j e (ω e))
      (unchangedInput_eq_paperForm ..)

set_option linter.constructorNameAsVariable false in
/-- The original two-tag terms, their sharp prices and their absolute-variation errors. -/
def SmallSharpRecordTerms : Prop :=
    ∃ c : ℝ, 0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y (fun L B =>
      ∀ (i : IntervalChoice) (u : Chamber → reservedCut.Half), Injective u →
      ∀ (Q : ∀ b,TheoremCBlock.AtomMeasure paperM0 blocks paperTail L b), (∀ b,IsPositiveRecord (Q b)) →
      ∀ (f : ScaleAtom L → Bool) (σ : ∀ b, Option ((productionData H).FS.Ib L b)) (t : (productionData H).FS.Tag)
        (φ : ∀ b, HPiece D L b), (∀ b, f b = true → RecordMoment (Q b) params.densityExponent) → (∀ b, hpieceCoef D L f σ t b (φ b) ≠ 0) →
      let E := hTermAtoms D L φ
      let K := fun b => hpieceK D L Q b (φ b)
      E.Nonempty →
      (∏ b, ((if b ∈ E then atomQ blocks paperTail paperPP paperEP L b else 1 : ℕ) : ℝ)) ≤
        ((blockScale*L:ℕ):ℝ)^stageTau →
      physicalQueryLaw.expect (fun j => (PI).expect (productionEnergy H L B K u i j)) ≤
        (∏ b, hpieceW D L Q b (φ b)) * ((1+scaleU blockScale M₀ Qc stageTau L) * (productionData H).Y L B) *
          (((stepR (mods L) E 1 : ℕ) : ℝ)^decay * intervalPrice i) +
        c * selectionVariation L E K * (L:ℝ)^(-(1/250:ℝ)) * density (blockScale*L) B)

set_option linter.constructorNameAsVariable false in
/-- Each nonempty, small-conductor term of the actual sharp first stage meets its physical
mass and bracket prices in both interval conventions. The separate remainder uses the
variation of the unfurled signed tensor, independently of those bracket prices. -/
theorem production_small_sharp_record_terms : SmallSharpRecordTerms H := by
  classical
  obtain ⟨c, hc, hraw⟩ := production_sharp_record_density H
  refine ⟨c,hc,?_⟩
  filter_upwards [hraw,production_sharp_fibre_price H,eventually_ge_atTop 1] with L hr hpr hL
  intro C hC hind B hB hY i u hu Q hQ f σ t φ hm hφ E K hn hsmall
  let W := ∏ b, hpieceW D L Q b (φ b)
  let base := (1+scaleU blockScale M₀ Qc stageTau L) * (productionData H).Y L B
  let err := c * selectionVariation L E K * (L:ℝ)^(-(1/250:ℝ)) * density (blockScale*L) B
  let price := fun j ω => slotMeanPrice (mods L) E L B (physicalDatum H L u i j ω)
  have hW : 0 ≤ W := prod_nonneg fun b _ => hpieceW_nonneg D L Q (fun b => (hQ b).1) b _
  have hbase : 0 ≤ base := mul_nonneg (by linarith [scaleU_nonneg blockScale M₀ Qc stageTau L])
    (Param.counterexample_pos params hC hY).le
  have hpoint (j) (hj : physicalQueryLaw.weight j ≠ 0) (ω) :
      productionEnergy H L B K u i j ω ≤ (W*base)*price j ω + err := by
    let dat := physicalDatum H L u i j ω
    let ν := tensorLaw (crtLaws blocks (prefix_pairwise (paper_pairwise L)) L K)
    let rawval := multilinearIntegral ν (fun v => paperForm (mods L) (paperCutoff (blockScale*L)) B (dat v))
    let modelval := multilinearIntegral ν (fun v => squareModelForm (mods L) E B (dat v))
    have hm0 := sharp_model_bound_on D L Q (fun b => (hQ b).1) (by norm_num [params]) (production_stage_moments H)
      (production_reserved_record H L) f σ t φ hφ hm (sharpModelInput L B E dat)
      (hpr C hC hind B hB hY φ u i j ω hn hsmall)
    have heq : multilinearIntegral (tensorLaw K) (sharpModelInput L B E dat) = modelval := by
      rw [multilinearIntegral_crt blocks (prefix_pairwise (paper_pairwise L)) L K]
      apply congrArg
      funext v y
      exact congrArg (squareModelForm (mods L) E B (dat v)) (Equiv.symm_apply_apply _ y)
    have hm1 : |modelval| ≤ W*(base*price j ω) := heq ▸ hm0
    have hd : |rawval - modelval| ≤ err := hr B i Q hQ φ u j ω hsmall
    rw [productionEnergy_eq_datum H L B K u i j hj ω]
    change |rawval| ≤ _
    calc _ = |modelval + (rawval-modelval)| := by ring_nf
         _ ≤ |modelval| + |rawval-modelval| := abs_add_le ..
         _ ≤ _ := (add_le_add hm1 hd).trans_eq (congrArg (· + err) (mul_assoc W base (price j ω)).symm)
  have hmean : physicalQueryLaw.expect (fun j => (PI).expect (price j)) ≤
      ((stepR (mods L) E 1 : ℕ) : ℝ)^decay * intervalPrice i := by
    have hleast : IsLeastCounterexample (productionData H).Y decay params.densityExponent C L B := ⟨hB,hY,hind⟩
    have hα := hleast.density_pos (by norm_num [params]) (dataY_empty D L).le
    have hcop (j : Chamber → QueryDepth paperPr paperH) (e : Chamber) :
        (revealedModulus blockScale paperPr paperH (j e)).Coprime (∏ b ∈ E, mods L b) :=
      Nat.Coprime.prod_right fun b _ => Nat.Coprime.coprime_dvd_left (revealedModulus_dvd _) (hcopM_of_data D L b)
    cases i with
    | none =>
      have hh := physicalQueryLaw.expect_mono (slotMeanPrice_uniform_depth (mods L) E (index_coprime_block D) u hu hL B hB.1 hα hcop)
      rwa [FiniteLaw.expect_const_mul,physicalUniformMoment] at hh
    | some it =>
      obtain ⟨S,t⟩ := it
      have hh := physicalQueryLaw.expect_mono (slotMeanPrice_fixed_depth (mods L) E (index_coprime_block D) u hu hL B hB.1 hα hcop S t)
      rwa [FiniteLaw.expect_const_mul,physicalFixedMoment] at hh
  exact average_price_add physicalQueryLaw (PI) (productionEnergy H L B K u i) price (mul_nonneg hW hbase) hpoint hmean

set_option linter.constructorNameAsVariable false in
/-- The original two-tag terms, their sharp prices and their absolute-variation errors. -/
def SmallSharpTermEstimate (P : ∀ L, ScaleAtom L → Prop) : Prop :=
    ∃ c : ℝ, 0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y (fun L B =>
      ∀ (left : Bool) (i : IntervalChoice) (u : Chamber → reservedCut.Half), Injective u →
      ∀ (f : ScaleAtom L → Bool) (σ : ∀ b, Option ((productionData H).FS.Ib L b)) (t : (productionData H).FS.Tag)
        (φ : ∀ b, HPiece D L b), (∀ b, f b = true → P L b) → (∀ b, hpieceCoef D L f σ t b (φ b) ≠ 0) →
      let E := hTermAtoms D L φ
      let Q := intervalIncrement H left i L
      let K := fun b => hpieceK D L Q b (φ b)
      E.Nonempty →
      (∏ b, ((if b ∈ E then atomQ blocks paperTail paperPP paperEP L b else 1 : ℕ) : ℝ)) ≤
        ((blockScale*L:ℕ):ℝ)^stageTau →
      physicalQueryLaw.expect (fun j => (PI).expect (productionEnergy H L B K u i j)) ≤
        (∏ b, hpieceW D L Q b (φ b)) * ((1+scaleU blockScale M₀ Qc stageTau L) * (productionData H).Y L B) *
          (((stepR (mods L) E 1 : ℕ) : ℝ)^decay * intervalPrice i) +
        c * selectionVariation L E K * (L:ℝ)^(-(1/250:ℝ)) * density (blockScale*L) B)

set_option linter.constructorNameAsVariable false in
/-- Each nonempty, small-conductor term of the actual sharp first stage meets its physical
mass and bracket prices in both interval conventions. The separate remainder uses the
variation of the unfurled signed tensor, independently of those bracket prices. -/
theorem production_small_sharp_terms_on (P : ∀ L, ScaleAtom L → Prop) (hP : UnitChangeSites H P) :
    SmallSharpTermEstimate H P := by
  obtain ⟨c,hc,h⟩ := production_small_sharp_record_terms H
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with L hL
  intro C hC hind B hB hY left i u hu f σ t φ hf
  let Q := intervalIncrement H left i L
  have hQ (b) : IsPositiveRecord (Q b) := by
    rcases intervalChange H left i L b with he | he | he
    · change IsPositiveRecord (intervalIncrement H left i L b)
      rw [he]; exact isPositiveRecord_wrapInc D L b
    · change IsPositiveRecord (intervalIncrement H left i L b)
      rw [he]; exact isPositiveRecord_envIncL D L b
    · change IsPositiveRecord (intervalIncrement H left i L b)
      rw [he]; exact isPositiveRecord_envIncR D L b
  exact hL C hC hind B hB hY i u hu Q hQ f σ t φ (fun b hb =>
    recordMoment_of_variation (Q b) (hQ b).1 _ (hP L b (hf b hb) _ (intervalChange H left i L b)))

/-- All selected middle, upper and tail increments and square-clique primes at least
2¹⁶ may occur together with the full signed matching correction. -/
theorem production_selected_small_sharp_terms
    (U : UpperRecordInputs hW A) (S : MiddleSideInputs hW A ChosenMiddle.prices)
    (H' : ComplementBounds (prefixOnly (refinementOfMiddle (U.toPrefix (hMR := hMR) (hFour := hFour)
      ChosenMiddle.prices) (signedMiddleRefinements (hMR := hMR) (hFour := hFour) U S))) d) :
    SmallSharpTermEstimate H' fullMomentSites :=
  production_small_sharp_terms_on H' fullMomentSites (unit_full_moment_sites (hMR := hMR) (hFour := hFour) U S H')

end Sarkozy.RecordInduction.Selected.Repair
