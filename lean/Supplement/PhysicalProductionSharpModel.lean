module

public import Supplement.PhysicalProductionSharpMarginals
public import Supplement.PhysicalProductionSum

/-! Density comparison for the actual signed sharp-first product. Both the input and the
square-step model are evaluated against the original tensor before applying a bracket. -/

@[expose] public section

namespace Sarkozy.RecordInduction.Production

open Finset Sarkozy.Structured Sarkozy.Functional Sarkozy.FourierArithmetic Sarkozy.BracketEnergy
  Sarkozy.PaperFrame Sarkozy.EnvelopeInputs Sarkozy.TheoremC

variable {J : Type} [Fintype J] [DecidableEq J] (m : J → ℕ) [∀ j, NeZero (m j)]

/-- A square-step model depends on its first argument on the selected coordinates and its
second argument on the remaining coordinates. -/
theorem square_model_congr (E : Finset J) {x x' y y' : ResidueSpace m}
    (hx : ∀ k ∈ E, x k = x' k) (hy : ∀ k ∉ E, y k = y' k)
    {D₀ : ℕ} (s : ZMod D₀) (B I : Finset ℤ) (c : ℤ) (M R n : ℕ) (Q : ℝ) :
    squareStepModel m E x s B I c M R n Q y = squareStepModel m E x' s B I c M R n Q y' := by
  have hf (a : ℤ) : InFibre m E x s a ↔ InFibre m E x' s a := by
    constructor <;> rintro ⟨ha,h⟩ <;> refine ⟨ha,fun k hk => ?_⟩
    · exact (h k hk).trans (hx k hk)
    · exact (h k hk).trans (hx k hk).symm
  have hs : stepResidues m E x s R c = stepResidues m E x' s R c := by
    ext j
    simp only [stepResidues,mem_filter,hf]
  unfold squareStepModel
  rw [hs]
  apply congrArg
  apply sum_congr rfl
  intro j _
  apply stepLift_congr
  intro k hk
  simp only [stepMap,hy k hk]

/-- Evaluate the square-step model directly at a tuple of block coordinates. -/
noncomputable def squareModelForm (E : Finset J) (B : Finset ℤ) (d : SlotDatum) (y : ResidueSpace m) : ℝ :=
  (squareStepModel m E y d.2.1 B (Icc (d.2.2.2 + 1) (d.2.2.2 + d.2.2.1)) d.2.2.2 d.2.2.1
    (stepR m E d.1) (blockScale * stepEll m E d.1 d.2.2.1)
    (paperCutoff (blockScale * stepEll m E d.1 d.2.2.1)) y).re

theorem squareModelForm_freeze (E : Finset J) (B : Finset ℤ) (d : Slot → SlotDatum)
    (v : Slot) (x y : ResidueSpace m) :
    squareModelForm m E B (d v) (freezeLabels E x y) =
      revealedModel m E B (fun v => (d v).1) (fun v => (d v).2.2.1) (fun v => (d v).2.2.2)
        (fun v => (d v).2.1) (fun v => paperCutoff (blockScale * stepEll m E (d v).1 (d v).2.2.1)) v x y := by
  apply congrArg Complex.re
  apply square_model_congr
  · intro b hb
    simp only [freezeLabels,hb,↓reduceIte]
  · intro b hb
    simp only [freezeLabels,hb,↓reduceIte]

/-- Any multilinear form which agrees with the reference off the selection is exactly its
structured energy with the selected fibre weight. -/
theorem tensor_eq_freeze (E : Finset J)
    (μ : ∀ b, FiniteLaw (Slot → ZMod (m b))) (K : ∀ b, SlotMeasure (ZMod (m b)))
    (hK : ∀ b ∉ E, K b = signedIntegral (μ b).weight) (g : Slot → ResidueSpace m → ℝ) :
    multilinearIntegral (tensorLaw K) g =
      structuredEnergy (FiniteLaw.tensor μ) (FiniteLaw.uniform Unit)
        (liftWeight E (selectedWeight E K) (uniformRest (Xa := fun b => ZMod (m b)) E))
        (fun _ v x y => g v (freezeLabels E x y)) := by
  rw [structuredEnergy_liftWeight E (FiniteLaw.tensor μ) _ (expect_tensor_restrict E μ)]
  apply multilinearIntegral_tensorLaw_eq_structuredEnergy
  intro w
  rw [tensor_weight]
  exact prod_congr rfl fun b _ => by rw [hK b b.2,lawDensity_signedIntegral_eq]

/-- The density comparison transfers to the original signed tensor on its native multilinear
forms. All identifications are made before specializing the residue alphabet. -/
theorem tensor_square_comparison (E : Finset J) (μ : ∀ b, FiniteLaw (Slot → ZMod (m b)))
    (K : ∀ b, SlotMeasure (ZMod (m b))) (hK : ∀ b ∉ E, K b = signedIntegral (μ b).weight)
    (B : Finset ℤ) (Q : ℝ) (d : Slot → SlotDatum) (r : ℝ)
    (bound : let ρ := liftWeight E (selectedWeight E K) (uniformRest (Xa := fun b => ZMod (m b)) E)
      |structuredEnergy (FiniteLaw.tensor μ) (FiniteLaw.uniform Unit) ρ
          (paperInputs m E Q B (fun v => (d v).1) (fun v => (d v).2.2.1) (fun _ v => (d v).2.2.2) (fun _ v => (d v).2.1)) -
        structuredEnergy (FiniteLaw.tensor μ) (FiniteLaw.uniform Unit) ρ
          (fun _ v x y => squareModelForm m E B (d v) (freezeLabels E x y))| ≤ r) :
    |multilinearIntegral (tensorLaw K) (fun v => paperForm m Q B (d v)) -
      multilinearIntegral (tensorLaw K) (fun v => squareModelForm m E B (d v))| ≤ r := by
  have he := tensor_eq_freeze m E μ K hK (fun v => paperForm m Q B (d v))
  have hm := tensor_eq_freeze m E μ K hK (fun v => squareModelForm m E B (d v))
  exact (congrArg abs (congrArg₂ (· - ·) he hm)).le.trans bound

end Sarkozy.RecordInduction.Production

namespace Sarkozy.RecordInduction.Selected.Repair

open Filter Finset Function Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor
  Sarkozy.MainAnchor Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.PaperFrame Sarkozy.Functional
  Sarkozy.DensityChain Sarkozy.DensityChain2 Sarkozy.Comparison Sarkozy.Structured
  Sarkozy.FourierArithmetic Sarkozy.EnvelopeInputs Sarkozy.EnvelopeEnergiesPaper Sarkozy.DensityFibre
  Sarkozy.TheoremC Sarkozy.BracketEnergy Sarkozy.IndexSupport Sarkozy.RecordInduction.BlockClosing
  Sarkozy.RecordInduction.Production

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  {I : PrefixFamily hW hMR hFour A} {G : Refinement I.toFamily} {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (prefixOnly G) d)

local notation "D" => productionData H
local notation "blocks" => paperAtomMap blockMap
local notation "mods" => crtModuli paperM0 blocks paperTail
local notation "hc" => index_coprime_block D
local notation "M₀" => modulus paperPr paperH
local notation "Qc" => cliqueConstant paperM0 paperEP

/-- The physical datum at every one of the 72 slots of either kind of interval. -/
noncomputable def physicalDatum (L : ℕ) (u : Chamber → reservedCut.Half) (i : IntervalChoice)
    (j : Chamber → QueryDepth paperPr paperH) (ω : PhysicalQueryIndices) : Slot → SlotDatum :=
  match i with
  | none => envSlots hc u L j ω
  | some (S,t) => fixSlots hc u L S t j ω

theorem physicalDatum_legal (L : ℕ) (u : Chamber → reservedCut.Half) (i : IntervalChoice)
    (j : Chamber → QueryDepth paperPr paperH) (ω : PhysicalQueryIndices) (v : Slot) :
    let d := physicalDatum H L u i j ω v
    d.1 ∣ M₀ ∧ (d.2.2.1 = blockScale*L ∨ d.2.2.1 = L) := by
  cases i with
  | none =>
    dsimp only [physicalDatum]
    rw [envSlots_len,envSlots_fst]
    unfold envD0 envM
    cases slotQuery u v
    · exact ⟨one_dvd _,Or.inl rfl⟩
    · exact ⟨revealedModulus_dvd _,Or.inr rfl⟩
  | some i =>
    rcases i with ⟨S,t⟩
    dsimp only [physicalDatum]
    rw [fixSlots_len,fixSlots_fst]
    unfold fixD0 fixM
    cases slotQuery u v
    · exact ⟨one_dvd _,Or.inl rfl⟩
    · dsimp only
      split_ifs
      · exact ⟨revealedModulus_dvd _,Or.inr rfl⟩
      · exact ⟨one_dvd _,Or.inl rfl⟩

/-- Original density comparison for every small sharp-first term. The signed term and the
model share the same physical records. The error pays their total variation before folding. -/
theorem production_sharp_record_density :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℕ in atTop, ∀ (B : Finset ℤ) (i : IntervalChoice)
        (Q : ∀ b,TheoremCBlock.AtomMeasure paperM0 blocks paperTail L b), (∀ b,IsPositiveRecord (Q b)) →
        ∀
        (φ : ∀ b, HPiece D L b) (u : Chamber → reservedCut.Half)
        (j : Chamber → QueryDepth paperPr paperH) (ω : PhysicalQueryIndices),
      let E := hTermAtoms D L φ
      let K := fun b => hpieceK D L Q b (φ b)
      let d := physicalDatum H L u i j ω
      let ν := tensorLaw (crtLaws blocks (prefix_pairwise (paper_pairwise L)) L K)
      (∏ b, ((if b ∈ E then atomQ blocks paperTail paperPP paperEP L b else 1 : ℕ) : ℝ)) ≤
        ((blockScale*L:ℕ):ℝ)^stageTau →
      |multilinearIntegral ν (fun v => paperForm (mods L) (paperCutoff (blockScale*L)) B (d v)) -
        multilinearIntegral ν (fun v => squareModelForm (mods L) E B (d v))| ≤
        C * selectionVariation L E K * (L:ℝ)^(-(1/250:ℝ)) * density (blockScale*L) B := by
  classical
  obtain ⟨c₁,c₇₁,h₁,h₇₁,hdc⟩ := density_dc_block' (1/100 : ℝ) (by norm_num)
  let C := dcConstant (prefixConductor (m₀ := paperM0) blocks (productionData H).R.P5) AnalyticStage.γ M₀
    (Fintype.card (ResidueSpace (blockModulus paperM0 blocks))) c₁ c₇₁
  refine ⟨C, dcConstant_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _) h₁.le h₇₁.le, ?_⟩
  have hm : 1 ≤ M₀ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have hcl : 1 ≤ Qc := Nat.one_le_iff_ne_zero.mpr (prod_ne_zero_iff.mpr fun _ _ => NeZero.ne _)
  filter_upwards [eventually_scaleConditions blockScale M₀ Qc 1 0 0 (by norm_num [blockScale]) hm hcl,
    eventually_ge_atTop 2] with L hsc hL
  intro B i Q hp φ u j ω E K d ν hsmall
  let μ := crtRef blocks paperTail (prefix_pairwise (paper_pairwise L)) (productionData H).R.μ₀ (productionData H).R.μp L
  let K' := crtLaws blocks (prefix_pairwise (paper_pairwise L)) L K
  let ρ := selectedFibreWeight L E K
  have hρ : selectedMarginalsUniform ρ := production_sharp_fibre_marginals H L _ hp φ
  have hEc (b) (hb : b ∉ E) : K' b = signedIntegral (μ b).weight := by
    have ho : K b = (productionData H).R.law paperTail L b := by
      change hpieceK D L _ b (φ b) = _
      rw [eq_mu_of_not_mem_hTermAtoms D L φ b hb]
      rfl
    rw [← crtLaws_blockRefLaws blocks paperTail (prefix_pairwise (paper_pairwise L)) (productionData H).R.μ₀ (productionData H).R.μp L b]
    exact congrArg (pullLaw (crtAtomEquiv blocks _ L b)) ho
  obtain ⟨q,cl,hDE,hq,hcl',hcl₀,hclQ,hco,hqN⟩ :=
    (moduli_paper D paper_pairwise paperEP_parity (Qcl := Qc) le_rfl L _ E).resolve_right (not_lt_of_ge hsmall)
  have hlegal (v) := physicalDatum_legal H L u i j ω v
  have hd : ∀ v, (d v).1 ∣ M₀ := fun v => (hlegal v).1
  have raw := hdc blocks paperTail (productionData H).R (A := B) (paper_pairwise L)
    ((productionData H).S.p_prime L) ((productionData H).S.p_inj L) hL hsc hm E hDE hq hcl' hcl₀ hclQ hco hqN
    (FiniteLaw.uniform Unit) ρ hρ (fun v => (d v).1) (fun v => Nat.pos_of_dvd_of_pos (hd v) hm) hd
    (fun v k => Nat.Coprime.coprime_dvd_left (hd v) (hcopM_of_data D L k)) (fun v => (d v).2.2.1)
    (fun v => (hlegal v).2) (fun _ v => (d v).2.2.2) (fun _ v => (d v).2.1) (fun _ => True)
    (fun _ v x y => squareModelForm (mods L) E B (d v) (freezeLabels E x y))
    (fun _ v x _ => funext (squareModelForm_freeze (mods L) E B d v x))
    (fun _ hn => absurd trivial hn) (by norm_num : 0 ≤ (1/250:ℝ))
    (by norm_num [AnalyticStage.γ])
  have ht : totalVariation ρ = selectionVariation L E K := by
    unfold ρ selectedFibreWeight
    rw [totalVariation_liftWeight,totalVariation_selectedWeight (Xa := fun b => ZMod (mods L b)) E K']
    exact prod_congr rfl fun b _ => sum_abs_lawDensity_pullLaw _ _
  rw [ht] at raw
  exact tensor_square_comparison (mods L) E μ K' hEc B _ d _ raw

/-- The interval increments in the matching and wrapping products are positive records. -/
theorem production_sharp_density_comparison :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℕ in atTop, ∀ (B : Finset ℤ) (left : Bool) (i : IntervalChoice)
        (φ : ∀ b, HPiece D L b) (u : Chamber → reservedCut.Half)
        (j : Chamber → QueryDepth paperPr paperH) (ω : PhysicalQueryIndices),
      let E := hTermAtoms D L φ
      let K := fun b => hpieceK D L (intervalIncrement H left i L) b (φ b)
      let d := physicalDatum H L u i j ω
      let ν := tensorLaw (crtLaws blocks (prefix_pairwise (paper_pairwise L)) L K)
      (∏ b, ((if b ∈ E then atomQ blocks paperTail paperPP paperEP L b else 1 : ℕ) : ℝ)) ≤
        ((blockScale*L:ℕ):ℝ)^stageTau →
      |multilinearIntegral ν (fun v => paperForm (mods L) (paperCutoff (blockScale*L)) B (d v)) -
        multilinearIntegral ν (fun v => squareModelForm (mods L) E B (d v))| ≤
        C * selectionVariation L E K * (L:ℝ)^(-(1/250:ℝ)) * density (blockScale*L) B := by
  obtain ⟨c,hc0,h⟩ := production_sharp_record_density H
  refine ⟨c,hc0,?_⟩
  filter_upwards [h] with L hL
  intro B left i
  apply hL B i
  intro b
  rcases intervalChange H left i L b with he | he | he
  · rw [he]; exact isPositiveRecord_wrapInc D L b
  · rw [he]; exact isPositiveRecord_envIncL D L b
  · rw [he]; exact isPositiveRecord_envIncR D L b

end Sarkozy.RecordInduction.Selected.Repair
