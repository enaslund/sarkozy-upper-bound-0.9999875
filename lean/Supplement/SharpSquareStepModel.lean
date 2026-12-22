module

public import Supplement.SharpFibreResidues
public import Sarkozy.DensityChain2.PaperTail

/-! Bound the canonical square-step model on a sharp first-stage fibre using
the induction hypothesis at the smaller child scale. The only energy input
in this estimate is the restoration of the child reference energy. -/

@[expose] public section

open Filter Finset
open scoped Topology Classical

namespace Sarkozy.RecordInduction.BlockClosing

open Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.Comparison Sarkozy.DensityFibre
  Sarkozy.DensityUpgrade Sarkozy.EnvelopeEnergiesPaper Sarkozy.EnvelopeInputsBlock
  Sarkozy.FirstStagePaper Sarkozy.GramBracketPaper Sarkozy.PartVLaws Sarkozy.Functional
  Sarkozy.FourierArithmetic Sarkozy.Structured Sarkozy.DensityChain2

variable {Bk : Type} [Fintype Bk] [DecidableEq Bk] {blockOf : PaperJ0 → Bk}
  {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle}
  {spec : ∀ b, PaperBlockSpec blockOf b} {In : FirstStageInputs blockOf}
  {Gi : GramInputs blockOf spec}

variable (F : PhysicalRecords hW hMR hFour spec In Gi)

local notation "D" => F.toData
local notation "m" => crtModuli paperM0 (paperAtomMap blockOf) paperTail

noncomputable def sharpScaleError (blockOf : PaperJ0 → Bk) (L : ℕ) : ℝ :=
  (1 + (firstStagePrefixModulus blockOf ^ 2 : ℕ) / (L : ℝ)) ^ 72 - 1

theorem sharpScaleError_nonneg (L : ℕ) : 0 ≤ sharpScaleError blockOf L := by
  apply sub_nonneg.mpr
  exact one_le_pow₀ (le_add_of_nonneg_right (by positivity))

theorem sharpScaleError_tendsto : Tendsto (sharpScaleError blockOf) atTop (𝓝 0) := by
  have h := tendsto_const_div_atTop_nhds_zero_nat ((firstStagePrefixModulus blockOf ^ 2 : ℕ) : ℝ)
  have h₁ : Tendsto (fun L : ℕ => 1 + ((firstStagePrefixModulus blockOf ^ 2 : ℕ) : ℝ) / L)
      atTop (𝓝 (1 : ℝ)) := by simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h
  have h₂ := (h₁.pow 72).sub_const 1
  rw [one_pow, sub_self] at h₂
  exact h₂

noncomputable abbrev sharpModelLaw (L : ℕ) := FiniteLaw.tensor
  (crtRef (paperAtomMap blockOf) paperTail (prefix_pairwise (paper_pairwise L))
    F.toData.R.μ₀ F.toData.R.μp L)

noncomputable def sharpSquareEnergy (L : ℕ) (A : Finset ℤ) (f : ∀ b, CPiece D L b)
    (Q : ℝ) (q : SharpLabels D L f × SpecLabels D L f) : ℝ :=
  let Es := termAtoms D L f
  let M := blockScale * L
  referenceEnergy (sharpModelLaw F L) (fun y => (squareStepModel (m L) Es
    (sharpRepresentative F L f q) (0 : ZMod 1) A (Icc 1 (M : ℤ)) 0 M
    (stepR (m L) Es 1) (blockScale * stepEll (m L) Es 1 M) Q y).re)

/-- At this cutoff, restoring the model of a child to the reference law at
its own scale suffices. The inequality does not contain the induction constant. -/
def SharpChildRestoration (L : ℕ) (f : ∀ b, CPiece D L b) (Q : ℝ) : Prop :=
  let Es := termAtoms D L f
  let ell := stepEll (m L) Es 1 (blockScale * L)
  ∀ B : Finset ℤ, B ⊆ Icc 1 ((blockScale * ell : ℕ) : ℤ) →
    referenceEnergy (sharpModelLaw F L) (child (m L) Es Q B (blockScale * ell)) ≤ F.toData.Y ell B

/-- The Fourier cutoff of the actual child scale. -/
noncomputable def sharpChildCutoff (L : ℕ) (f : ∀ b, CPiece D L b) : ℝ :=
  paperCutoff (blockScale * stepEll (m L) (termAtoms D L f) 1 (blockScale * L))

/-- The monotone paper tail restores the child to the reference at its own scale. -/
theorem sharpChildRestored (L : ℕ) (f : ∀ b, CPiece D L b) :
    SharpChildRestoration F L f (sharpChildCutoff F L f) := by
  intro B _
  exact hrest_block (T := paperTailPrimes) D (fun _ h => paperTailPrimes_mono h)
    (paperTailPrimes_prime L) (fun _ h => paperTailPrimes_large h) _ paper_pairwise
    (termAtoms D L f) 1 (blockScale * L) le_rfl B

private theorem stepPrice (L : ℕ) (f : ∀ b, CPiece D L b) :
    ((stepR (m L) (termAtoms D L f) 1 : ℕ) : ℝ) ^ decay ≤
      ∏ b ∈ termAtoms D L f, TheoremCBlock.selectionFactor decay paperTail F.toData.S.selPre L b := by
  have hp := prefix_pairwise (paper_pairwise L)
  rw [EnvelopeInputs.stepR_rpow_eq_prod_coprime _ (crtModuli_pairwise _ (paper_pairwise L))]
  refine Finset.prod_le_prod₀ (fun b _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) (fun b _ => ?_)
  exact hselF_of_parity D hp (parity_blockPaperStandingAt _ decay (by norm_num [decay]) recordIndex)
    (hsel_blockPaperStandingAt _ decay (by norm_num [decay]) recordIndex) L b

private theorem activeModulus {L : ℕ} (hn : Function.Surjective (paperAtomMap blockOf))
    {f : ∀ b, CPiece D L b} {σ : ∀ b, Option (F.toData.FS.Ib L b)} {j : _}
    (hσ : σ ≠ fun _ => none) (hf : ∀ b, cpieceCoef D L σ j b (f b) ≠ 0) :
    1 < ∏ b ∈ termAtoms D L f, m L b := by
  classical
  obtain ⟨b,hb⟩ : ∃ b, σ b ≠ none := by
    by_contra! h
    exact hσ (funext h)
  have hmem : b ∈ termAtoms D L f := by
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    have h := hf b
    cases he : f b with
    | inl o => cases o with
      | none => simp [he, cpieceCoef, hb] at h
      | some t => rfl
    | inr a => rfl
  have h2 := two_le_crtModuli F.toData.S.m₀_eq F.toData.S.pp_prime F.toData.S.ep_pos hn F.toData.S.p_prime L b
  exact h2.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero (prod_ne_zero_iff.mpr fun t _ => NeZero.ne (m L t)))
    (dvd_prod_of_mem _ hmem))

theorem sharpSquareEnergy_le {L : ℕ} (hL : 2 ≤ L) {A : Finset ℤ}
    (hA : Admissible (blockScale * L) A) {C : ℝ} (hC : 1 ≤ C)
    (hind : ∀ k : ℕ, 1 ≤ k → k < L → Param.EnergyUpperBoundAt params F.toData.Y C k)
    (hn : Function.Surjective (paperAtomMap blockOf)) {σ : ∀ b, Option (F.toData.FS.Ib L b)}
    (hσ : σ ≠ fun _ => none) {j : _} (f : ∀ b, CPiece D L b)
    (hf : ∀ b, cpieceCoef D L σ j b (f b) ≠ 0) {Q : ℝ} (hrest : SharpChildRestoration F L f Q)
    (q : SharpLabels D L f × SpecLabels D L f) :
    sharpSquareEnergy F L A f Q q ≤ (1 + sharpScaleError blockOf L) * C * (L : ℝ)^(-decay) *
      (∏ b ∈ termAtoms D L f, TheoremCBlock.selectionFactor decay paperTail F.toData.S.selPre L b) *
      termFibreDensity D L A f q ^ params.densityExponent := by
  let Es := termAtoms D L f
  let M := blockScale * L
  let R := stepR (m L) Es 1
  have hp := prefix_pairwise (paper_pairwise L)
  have hpair := crtModuli_pairwise (paperAtomMap blockOf) (paper_pairwise L)
  have hK : 1 ≤ blockScale := by norm_num [blockScale]
  have hM : 1 ≤ M := Nat.mul_pos hK (by omega)
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hL' : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hK' : (0 : ℝ) < blockScale := by exact_mod_cast hK
  have hR := leastSquare_step_conditions (m L) (E := Es) (D0 := 1) (by decide)
    (fun _ => Nat.coprime_one_left _) hpair
  have hR0 : 1 ≤ R := hR.1
  have hu : (((R : ℝ) * ((blockScale * stepEll (m L) Es 1 M : ℕ) : ℝ)) / M)^72 ≤
      1 + sharpScaleError blockOf L := by
    have he (x : ℝ) : 1 + (x - 1) = x := by ring
    rw [sharpScaleError, he]
    apply pow_le_pow_left₀ (by positivity)
    have hcut := (stepScale_lambda hK hR0 hM).2.1.le
    push_cast
    refine hcut.trans (add_le_add le_rfl ?_)
    dsimp only [M]
    push_cast
    rw [mul_div_mul_left _ _ hK'.ne']
    exact div_le_div_of_nonneg_right (by exact_mod_cast sharpStep_le F L f) hL'.le
  have hpos := tensor_slot_reflection_positive _ (crtRef_slotReflectionPositive _ _ hp _ _ L
    (fun β => (F.toData.R.rp₀ β).slot) (fun j => (F.toData.R.rpp _ (F.toData.S.p_prime L j)).slot))
  have hinv := crtRef_squareAffineInvariant (paperAtomMap blockOf) paperTail hp F.toData.R.μ₀ F.toData.R.μp L
    F.toData.R.inv₀ F.toData.R.invp
  have h := changed_slot_bound_paper (a := decay) (θ := params.densityExponent)
    (C0 := C) (u := sharpScaleError blockOf L) (Yf := F.toData.Y) (m L) (sharpModelLaw F L) hpos Es (sharpRepresentative F L f q)
    (D0 := 1) (by decide) (0 : ZMod 1) (fun _ => Nat.coprime_one_left _) hpair A hA.2 0 hM hL
    (Or.inl rfl) (fun e => (activeModulus F hn hσ hf).ne (by simpa only [one_mul] using e.1.symm)) Q
    (by norm_num [decay]) paper_theta_pos.le (paper_theta_le.trans (by norm_num)) (by linarith : 0 ≤ C)
    hind hrest (fun j G => tensor_expect_stepMapOff (m L) _ hinv Es (isSquare_leastSquare _)
      hR.2.2.2 0 j G) hu
  simp only [zero_add] at h
  rw [sharpFibreDensity_eq F L A hA f q] at h
  change sharpSquareEnergy F L A f Q q ≤ _ at h
  refine h.trans ?_
  dsimp only [M, Es]
  rw [div_self hM'.ne', one_mul]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (termFibreDensity_nonneg D L A f q) _)
  refine mul_le_mul_of_nonneg_left (stepPrice F L f) (mul_nonneg (mul_nonneg ?_ (by linarith))
    (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  linarith [sharpScaleError_nonneg (blockOf := blockOf) L]

end Sarkozy.RecordInduction.BlockClosing
