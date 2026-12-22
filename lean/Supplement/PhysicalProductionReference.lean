module

public import Supplement.PhysicalProductionTermEnergy

/-! The all-reference term has no selected modulus. Whole slots retain exactly the parent
reference, and every revealed interval has genuinely smaller length. -/

@[expose] public section

namespace Sarkozy.RecordInduction.Selected.Repair

open Filter Finset Function Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor
  Sarkozy.MainAnchor Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.PaperFrame Sarkozy.Functional
  Sarkozy.DensityChain Sarkozy.DensityChain2 Sarkozy.Comparison Sarkozy.Structured
  Sarkozy.FourierArithmetic Sarkozy.EnvelopeInputs Sarkozy.EnvelopeEnergiesPaper
  Sarkozy.TheoremC Sarkozy.BracketEnergy Sarkozy.IndexSupport Sarkozy.RecordInduction.BlockClosing
  Sarkozy.RecordInduction.Production Sarkozy.DensityFibre

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  {I : PrefixFamily hW hMR hFour A} {G : Refinement I.toFamily} {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (prefixOnly G) d)

local notation "D" => productionData H
local notation "blocks" => paperAtomMap blockMap
local notation "mods" => crtModuli paperM0 blocks paperTail
local notation "M₀" => modulus paperPr paperH
local notation "Qc" => cliqueConstant paperM0 paperEP
local notation "PI" => FiniteLaw.uniform PhysicalQueryIndices

private theorem whole_price (L : ℕ) (B : Finset ℤ) (hB : B ⊆ Icc 1 ((blockScale*L:ℕ):ℤ))
    (hα : 0 < density (blockScale*L) B) (s : Slot → SlotDatum) :
    mainPrice (paperPrice (mods L) ∅ (fun v => (s v).1) (fun v => (s v).2.2.1) L)
      (paperMeanDensity (FiniteLaw.uniform Unit) B (fun v => (s v).1) (fun v => (s v).2.2.1)
        (fun _ v => (s v).2.2.2) (fun _ v => (s v).2.1)) (fun v => s v ≠ wholeDatum L)
      decay params.densityExponent (density (blockScale*L) B) = slotMeanPrice (mods L) ∅ L B s := by
  unfold slotMeanPrice mainPrice
  congr 1
  rw [prod_filter,prod_filter]
  apply prod_congr rfl
  intro v _
  by_cases hv : s v = wholeDatum L
  · have hd : paperMeanDensity (FiniteLaw.uniform Unit) B (fun v => (s v).1) (fun v => (s v).2.2.1)
        (fun _ v => (s v).2.2.2) (fun _ v => (s v).2.1) v = density (blockScale*L) B := by
      unfold paperMeanDensity
      rw [FiniteLaw.expect_const]
      change datumDensity B (s v) = _
      rw [hv,datumDensity_wholeDatum B hB]
    simp [hv,hd,hα.ne']
  · simp [hv]

private theorem reference_slots {C : ℝ} {L : ℕ} {B : Finset ℤ}
    (hl : IsLeastCounterexample (productionData H).Y decay params.densityExponent C L B)
    (hC : 0 ≤ C) (hL : 2 ≤ L) (hsc : ScaleConditionsAt blockScale M₀ Qc 1 0 0 L)
    {C₁ C₇₁ : ℝ} (hdcb : DCBlockProp (1/100:ℝ) C₁ C₇₁)
    (s : Slot → SlotDatum) (hdvd : ∀ v, (s v).1 ∣ M₀)
    (hsize : ∀ v, s v = wholeDatum L ∨ (s v).2.2.1 = L) :
    |multilinearIntegral (tensorLaw (crtLaws blocks (prefix_pairwise (paper_pairwise L)) L ((productionData H).R.law paperTail L)))
      (fun v => paperForm (mods L) (paperCutoff (blockScale*L)) B (s v))| ≤
      (1 + scaleU blockScale M₀ Qc stageTau L) * slotMeanPrice (mods L) ∅ L B s * (productionData H).Y L B +
      dcConstant (prefixConductor (m₀ := paperM0) blocks (productionData H).R.P5) AnalyticStage.γ M₀
        (Fintype.card (ResidueSpace (blockModulus paperM0 blocks))) C₁ C₇₁ *
        (L:ℝ)^(-(1/250 : ℝ)) * density (blockScale*L) B := by
  classical
  let Q' (v : Slot) := paperCutoff (blockScale * stepEll (mods L) ∅ (s v).1 (s v).2.2.1)
  let hpair := paper_pairwise L
  have hM : 0 < M₀ := Nat.pos_of_ne_zero (NeZero.ne _)
  have hQcl : 1 ≤ Qc := Nat.one_le_iff_ne_zero.mpr (prod_ne_zero_iff.mpr fun _ _ => NeZero.ne _)
  have h1 (v) := Nat.pos_of_dvd_of_pos (hdvd v) hM
  have hcop (v b) := Nat.Coprime.coprime_dvd_left (hdvd v) (hcopM_of_data D L b)
  have hlen (v) : (s v).2.2.1 = blockScale*L ∨ (s v).2.2.1 = L := by
    rcases hsize v with h | h
    · exact Or.inl (by rw [h]; rfl)
    · exact Or.inr h
  have hqN : ((1:ℕ):ℝ) ≤ ((blockScale*L:ℕ):ℝ)^stageTau := by
    rw [Nat.cast_one]
    exact Real.one_le_rpow (by exact_mod_cast (show 1 ≤ blockScale*L from Nat.mul_pos
      (by norm_num [blockScale]) (by omega))) (by norm_num [stageTau])
  have hsel := hsel_of_positive_laws (prefix_pairwise hpair) ((productionData H).R.law paperTail L) ∅ (by simp)
  have hd := hdcb blocks paperTail (productionData H).R (A := B) hpair ((productionData H).S.p_prime L)
    ((productionData H).S.p_inj L) hL hsc hM ∅ (qE := 1) (cE := 1) (by simp) (by simp) (by exact ⟨1,rfl⟩)
    one_ne_zero hQcl (Nat.coprime_one_left _) hqN (FiniteLaw.uniform Unit) _
    (selectedMarginalsUniform_liftWeight_uniform ∅ _ hsel) (fun v => (s v).1) h1 hdvd hcop
    (fun v => (s v).2.2.1) hlen (fun _ v => (s v).2.2.2) (fun _ v => (s v).2.1)
    (fun _ => True) (fun _ => revealedModel (mods L) ∅ B
      (fun v => (s v).1) (fun v => (s v).2.2.1) (fun v => (s v).2.2.2) (fun v => (s v).2.1) Q')
    (fun _ _ _ _ => rfl) (fun _ hv => (hv trivial).elim) (by norm_num : 0 ≤ (1/250:ℝ)) (by norm_num [AnalyticStage.γ])
  rw [totalVariation_liftWeight] at hd
  have hz := (dataY_empty D L).le
  have hh := block_energy_le_structured_data D hpair hl (by norm_num [params]) (by norm_num [params])
    (by norm_num [decay]) hC hL hz hsc hM ((productionData H).R.law paperTail L) ∅ (fun _ _ => rfl) (qE := 1) (cE := 1)
    (by simp) (by simp) (by exact ⟨1,rfl⟩) one_ne_zero hQcl (Nat.coprime_one_left _) hqN
    (paperCutoff (blockScale*L)) s h1 hdvd hcop hlen (fun v => s v ≠ wholeDatum L)
    (fun v hv hp => by
      have hs := (hsize v).resolve_left hv
      have hk : 2 ≤ blockScale := by norm_num [blockScale]
      have hh := Nat.mul_le_mul_right L hk
      rw [hs] at hp
      omega) Q'
    (fun v hv x => by
      have he : s v = wholeDatum L := not_not.mp hv
      rw [dataY_eq_referenceEnergy D L hpair B]
      apply le_of_eq
      apply congrArg (referenceEnergy _)
      funext y
      let value (a : SlotDatum) := (squareStepModel (mods L) ∅ x a.2.1 B
        (Icc (a.2.2.2+1) (a.2.2.2+a.2.2.1)) a.2.2.2 a.2.2.1
        (stepR (mods L) ∅ a.1) (blockScale * stepEll (mods L) ∅ a.1 a.2.2.1)
        (paperCutoff (blockScale * stepEll (mods L) ∅ a.1 a.2.2.1)) y).re
      change value (s v) = _
      rw [he]
      exact squareStepModel_whole _ B L (by omega) x _ y)
    (fun v _ T _ => hrest_block (T := paperTailPrimes) D (fun _ h => paperTailPrimes_mono h)
      (paperTailPrimes_prime L) (fun _ h => paperTailPrimes_large h) _ paper_pairwise ∅ (s v).1 (s v).2.2.1
      ((hlen v).elim (fun h => h.le) (fun h => h.trans_le (Nat.le_mul_of_pos_left _ (by norm_num [blockScale])))) T)
    hd (by simp)
  rw [whole_price L B hl.admissible.1 (hl.density_pos (by norm_num [params]) hz) s] at hh
  let : IsEmpty {b : ScaleAtom L // b ∈ (∅ : Finset (ScaleAtom L))} := ⟨fun b => notMem_empty _ b.2⟩
  simpa only [Fintype.prod_empty,one_mul] using hh

private noncomputable def intervalSlots (hc : Pairwise (Nat.Coprime on fun q => paperPr q ^ paperH q))
    (u : Chamber → reservedCut.Half) (L : ℕ) (choice : IntervalChoice) (j : Chamber → QueryDepth paperPr paperH)
    (ω : PhysicalQueryIndices) (v : Slot) : SlotDatum :=
  match choice with
  | none => envSlots hc u L j ω v
  | some (S,t) => fixSlots hc u L S t j ω v

private theorem intervalSlots_shape (hc : Pairwise (Nat.Coprime on fun q => paperPr q ^ paperH q))
    (u : Chamber → reservedCut.Half) (L : ℕ) (choice : IntervalChoice) (j : Chamber → QueryDepth paperPr paperH)
    (ω : PhysicalQueryIndices) (v : Slot) :
    let s := intervalSlots hc u L choice j ω v
    s.1 ∣ M₀ ∧ (s = wholeDatum L ∨ s.2.2.1 = L) := by
  cases choice with
  | none =>
    change (envSlots hc u L j ω v).1 ∣ M₀ ∧ _
    constructor
    · rw [envSlots_fst hc u L j ω v]
      unfold envD0
      split
      · exact revealedModulus_dvd (pr := paperPr) (h := paperH) _
      · exact one_dvd _
    · cases h : slotQuery u v with
      | none => exact Or.inl (envSlots_of_none hc u j ω v h)
      | some e => exact Or.inr (envSlots_length_of_some hc u j ω v e h)
  | some p =>
    rcases p with ⟨S,t⟩
    change (fixSlots hc u L S t j ω v).1 ∣ M₀ ∧ _
    constructor
    · rw [fixSlots_fst hc u L S t j ω v]
      unfold fixD0
      split
      · split_ifs
        · exact revealedModulus_dvd (pr := paperPr) (h := paperH) _
        · exact one_dvd _
      · exact one_dvd _
    · cases h : fixChanged u S v with
      | false => exact Or.inl (fixSlots_of_not_changed hc u S t j ω v h)
      | true => exact Or.inr (fixSlots_length_of_changed hc u S t j ω v h)

/-- The all-reference term for all six random intervals and every choice of fixed intervals.
It has the same conductor cost and density-linear error as the small changed terms. -/
theorem production_reference_energy :
    ∃ c : ℝ, 0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y (fun L B =>
      ∀ (u : Chamber → reservedCut.Half), Injective u → ∀ choice : IntervalChoice,
      physicalQueryLaw.expect (fun j => (PI).expect
        (productionEnergy H L B ((productionData H).R.law paperTail L) u choice j)) ≤
          (1 + scaleU blockScale M₀ Qc stageTau L) * intervalPrice choice * (productionData H).Y L B +
          c * (L:ℝ)^(-(1/250:ℝ)) * density (blockScale*L) B) := by
  classical
  obtain ⟨c₁,c₇₁,h₁,h₇₁,hdcb⟩ := density_dc_block' (1/100:ℝ) (by norm_num)
  let c := dcConstant (prefixConductor (m₀ := paperM0) blocks (productionData H).R.P5) AnalyticStage.γ M₀
    (Fintype.card (ResidueSpace (blockModulus paperM0 blocks))) c₁ c₇₁
  refine ⟨c,dcConstant_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _) h₁.le h₇₁.le,?_⟩
  have hm : 1 ≤ M₀ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have hcl : 1 ≤ Qc := Nat.one_le_iff_ne_zero.mpr (prod_ne_zero_iff.mpr fun _ _ => NeZero.ne _)
  filter_upwards [eventually_scaleConditions blockScale M₀ Qc 1 0 0 (by norm_num [blockScale]) hm hcl,
    eventually_ge_atTop 2] with L hsc hL
  intro C hC hind B hB hY u hu choice
  have hl : IsLeastCounterexample (productionData H).Y decay params.densityExponent C L B :=
    ⟨hB,hY,fun k h₁ h₂ => hind k h₁ h₂⟩
  let hc := index_coprime_block D
  have hpos := hl.density_pos (by norm_num [params]) (dataY_empty D L).le
  have hY₀ : 0 ≤ (productionData H).Y L B := le_trans (mul_nonneg (mul_nonneg (zero_le_one.trans hC)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (Real.rpow_nonneg (density_nonneg _ _) _)) hl.lower.le
  have hcop (j : Chamber → QueryDepth paperPr paperH) (e : Chamber) :
      (revealedModulus blockScale paperPr paperH (j e)).Coprime (∏ b ∈ (∅ : Finset (ScaleAtom L)), mods L b) := by simp
  have ha : 0 ≤ 1 + scaleU blockScale M₀ Qc stageTau L := by linarith [scaleU_nonneg blockScale M₀ Qc stageTau L]
  let pr j ω := slotMeanPrice (mods L) ∅ L B (intervalSlots hc u L choice j ω)
  apply (one_mul _).le.trans'
  apply average_slot_energy physicalQueryLaw (PI) zero_le_one ha hY₀ (pr := pr)
  · intro j hj ω
    rw [one_mul]
    have hs := intervalSlots_shape hc u L choice j ω
    have key := reference_slots H hl (zero_le_one.trans hC) hL hsc hdcb
      (intervalSlots hc u L choice j ω) (fun v => (hs v).1) (fun v => (hs v).2)
    suffices hinputs : productionEnergy H L B ((productionData H).R.law paperTail L) u choice j ω =
        |multilinearIntegral (tensorLaw (crtLaws blocks (prefix_pairwise (paper_pairwise L)) L
          ((productionData H).R.law paperTail L))) (fun v => paperForm (mods L) (paperCutoff (blockScale*L))
            B (intervalSlots hc u L choice j ω v))| by
      exact hinputs.trans_le key
    let absEnergy ts := |multilinearIntegral (tensorLaw (crtLaws blocks (prefix_pairwise (paper_pairwise L))
      L ((productionData H).R.law paperTail L))) ts|
    cases choice with
    | none =>
      have hJ e (hh : (j e none : ℕ) = 0) : False := hj (queryLaw_weight_eq_zero D j e hh)
      exact congrArg absEnergy (pairInputs_eq_slotDatum (mods L) u _ _ ω (paperCutoff (blockScale*L)) B
        (fun e => envDatum hc L j e (ω e)) (wholeDatum L)
        (fun e => revealedInputCRT_eq_paperForm hc D L B j e (ω e) (hJ e))
        (unchangedInput_eq_paperForm _ _ _ _))
    | some p =>
      rcases p with ⟨S,t⟩
      exact congrArg absEnergy (pairInputs_eq_slotDatum (mods L) u _ _ ω (paperCutoff (blockScale*L)) B
        (fun e => fixDatum hc L S t j e (ω e)) (wholeDatum L)
        (fun e => revealedSlot_wrapInputCRT_eq_paperForm hc L B S t j e (ω e))
        (unchangedInput_eq_paperForm _ _ _ _))
  · cases choice with
    | none =>
      have h := physicalQueryLaw.expect_mono (slotMeanPrice_uniform_depth (mods L) ∅ hc u hu (by omega) B hB.1 hpos hcop)
      rwa [FiniteLaw.expect_const_mul,stepR_empty_one,Nat.cast_one,Real.one_rpow,one_mul,physicalUniformMoment] at h
    | some p =>
      rcases p with ⟨S,t⟩
      have h := physicalQueryLaw.expect_mono (slotMeanPrice_fixed_depth (mods L) ∅ hc u hu (by omega) B hB.1 hpos hcop S t)
      rwa [FiniteLaw.expect_const_mul,stepR_empty_one,Nat.cast_one,Real.one_rpow,one_mul,physicalFixedMoment] at h

end Sarkozy.RecordInduction.Selected.Repair
