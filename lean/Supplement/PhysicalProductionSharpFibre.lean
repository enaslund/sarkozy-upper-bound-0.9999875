module

public import Supplement.PhysicalProductionSharpModel

/-! The energy of the physical reference outside the sharp selection on each square-step
fibre. The selected labels are held fixed through the CRT and the density induction. -/

@[expose] public section

namespace Sarkozy.RecordInduction.Production

open Finset Sarkozy.Structured Sarkozy.Functional Sarkozy.FourierArithmetic Sarkozy.BracketEnergy
  Sarkozy.PaperFrame Sarkozy.EnvelopeInputs Sarkozy.EnvelopeEnergiesPaper Sarkozy.TheoremC

variable {J : Type} [Fintype J] [DecidableEq J] {Y X : J → Type}
  [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)] [∀ j, Fintype (X j)] [∀ j, DecidableEq (X j)]

theorem tensor_expect_pull (e : ∀ j, Y j ≃ X j) (μ : ∀ j, FiniteLaw (Slot → X j))
    (F : (Slot → ∀ j, Y j) → ℝ) :
    (FiniteLaw.tensor fun j => pullFiniteLaw (e j) (μ j)).expect F =
      (FiniteLaw.tensor μ).expect (fun z => F (fun v j => (e j).symm (z v j))) := by
  rw [FiniteLaw.expect_eq_signedIntegral,FiniteLaw.expect_eq_signedIntegral,
    FiniteLaw.signedIntegral_tensor,FiniteLaw.signedIntegral_tensor]
  simp_rw [← pullLaw_signedIntegral]
  exact tensorLaw_pullLaw e _ F

/-- Reading the unrestricted reference on the cyclic coordinates and freezing the selected
labels leaves the exact reference marginal on the outside block coordinates. -/
theorem outside_diagonal_pull (e : ∀ j, Y j ≃ X j) (μ : ∀ j, FiniteLaw (Slot → X j))
    (E : Finset J) (z : ∀ j, X j) (g : (∀ j, Y j) → ℝ) :
    referenceEnergy (FiniteLaw.tensor fun j : {j // j ∉ E} => μ j)
      (fun w => g (fun j => (e j).symm ((joinLabels E (selLabel E z) w) j))) =
    referenceEnergy (FiniteLaw.tensor fun j => pullFiniteLaw (e j) (μ j))
      (fun y => g (freezeLabels E (fun j => (e j).symm (z j)) y)) := by
  unfold referenceEnergy
  rw [tensor_expect_pull]
  rw [← expect_tensor_restrict E μ]
  apply FiniteLaw.expect_congr
  intro w
  apply prod_congr rfl
  intro v _
  apply congrArg g
  funext j
  by_cases hj : j ∈ E
  · simp only [joinLabels_mem E _ _ ⟨j,hj⟩,freezeLabels,hj,↓reduceIte,selLabel]
  · simp only [joinLabels_not_mem E _ _ ⟨j,hj⟩,freezeLabels,hj,↓reduceIte,restLabel]

section Term

open Sarkozy.BlockFrame Sarkozy.DensityFibre

variable {a : ℝ} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {m₀ : J₀ → ℕ} [∀ b, NeZero (m₀ b)]
  {Bk : Type} [Fintype Bk] [DecidableEq Bk] {blk : J₀ → Bk}
  {T : ℕ → Type} [∀ L, Fintype (T L)] [∀ L, DecidableEq (T L)]
  {p : ∀ L, T L → ℕ} [∀ L j, NeZero (p L j)]
  {P : Type} [Fintype P] [DecidableEq P] {pr h : P → ℕ} [∀ q, NeZero (pr q ^ h q)]
  {Et : Type} [Fintype Et] [DecidableEq Et]

/-- The diagonal of the native reference on the complement, for one fixed tuple of
selected labels. -/
noncomputable def termOutsideDiagonal (D : TheoremCBlock.ComparisonData a m₀ blk p pr h Et)
    (L : ℕ) (φ : ∀ b, HPiece D L b) (g : (∀ b, BlockFrame.BlockLabel m₀ blk p L b) → ℝ)
    (z : ∀ b : {b // b ∈ hTermAtoms D L φ}, BlockFrame.BlockLabel m₀ blk p L b) : ℝ :=
  referenceEnergy (hTermOutside D L φ) (fun w => g (joinLabels (hTermAtoms D L φ) z w))

end Term

end Sarkozy.RecordInduction.Production

namespace Sarkozy.RecordInduction.Selected.Repair

open Filter Finset Function Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor
  Sarkozy.MainAnchor Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.PaperFrame Sarkozy.Functional
  Sarkozy.DensityChain Sarkozy.DensityChain2 Sarkozy.Comparison Sarkozy.Structured
  Sarkozy.FourierArithmetic Sarkozy.EnvelopeInputs Sarkozy.EnvelopeEnergiesPaper Sarkozy.DensityFibre
  Sarkozy.TheoremC Sarkozy.BracketEnergy Sarkozy.IndexSupport Sarkozy.RecordInduction.BlockClosing
  Sarkozy.RecordInduction.Production Sarkozy.DensityUpgrade Sarkozy.DensityMoments

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  {I : PrefixFamily hW hMR hFour A} {G : Refinement I.toFamily} {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (prefixOnly G) d)

local notation "D" => productionData H
local notation "blocks" => paperAtomMap blockMap
local notation "mods" => crtModuli paperM0 blocks paperTail
local notation "M₀" => modulus paperPr paperH
local notation "Qc" => cliqueConstant paperM0 paperEP

noncomputable def sharpModelInput (L : ℕ) (B : Finset ℤ) (E : Finset (ScaleAtom L)) (d : Slot → SlotDatum)
    (v : Slot) (z : ∀ b, BlockFrame.BlockLabel paperM0 blocks paperTail L b) : ℝ :=
  squareModelForm (mods L) E B (d v) ((crtLabelEquiv blocks (prefix_pairwise (paper_pairwise L)) L).symm z)

/-- The cyclic coordinates of fixed selected labels. The outside coordinates are set to
zero as neither the fibre count nor the first argument of the square-step model uses them. -/
noncomputable def sharpFibreLabel (L : ℕ) (E : Finset (ScaleAtom L))
    (z : ∀ b : {b // b ∈ E}, BlockFrame.BlockLabel paperM0 blocks paperTail L b) : ResidueSpace (mods L) :=
  fun b => if hb : b ∈ E then (crtAtomEquiv blocks (prefix_pairwise (paper_pairwise L)) L b).symm (z ⟨b,hb⟩) else 0

/-- With the selected block labels fixed, the actual outside diagonal is the reference
energy of the corresponding square-step fibre, including its true complement law. -/
theorem sharp_model_diagonal (L : ℕ) (B : Finset ℤ) (φ : ∀ b, HPiece D L b) (d : Slot → SlotDatum)
    (v : Slot) (z : ∀ b : {b // b ∈ hTermAtoms D L φ}, BlockFrame.BlockLabel paperM0 blocks paperTail L b) :
    let E := hTermAtoms D L φ
    let x := sharpFibreLabel L E z
    termOutsideDiagonal D L φ (sharpModelInput L B E d v) z =
      referenceEnergy (FiniteLaw.tensor (crtRef blocks paperTail (prefix_pairwise (paper_pairwise L))
        (productionData H).R.μ₀ (productionData H).R.μp L))
        (revealedModel (mods L) E B (fun v => (d v).1) (fun v => (d v).2.2.1) (fun v => (d v).2.2.2)
          (fun v => (d v).2.1) (fun v => paperCutoff (blockScale*stepEll (mods L) E (d v).1 (d v).2.2.1)) v x) := by
  intro E x
  let e := crtAtomEquiv (m₀ := paperM0) (p := paperTail) blocks (prefix_pairwise (paper_pairwise L)) L
  let μ := blockRefLaw blocks paperTail (productionData H).R.μ₀ (productionData H).R.μp L
  let Z (b : ScaleAtom L) := e b (x b)
  have hsel : selLabel E Z = z := by
    funext b
    simp only [selLabel,Z,x,sharpFibreLabel,b.2,↓reduceDIte,e,Equiv.apply_symm_apply]
  have hh := outside_diagonal_pull e μ E Z (squareModelForm (mods L) E B (d v))
  rw [hsel] at hh
  apply hh.trans
  apply congrArg
  funext y
  simpa only [Z,Equiv.symm_apply_apply] using squareModelForm_freeze (mods L) E B d v x y

/-- Exact quantitative diagonal bound on every nonempty small physical selection at a
least density counterexample, for all fixed sharp and spectator labels. -/
theorem production_sharp_slot_bound :
    AtCounterexamplesC params (productionData H).Y (fun C L B => ∀ (φ : ∀ b, HPiece D L b)
      (u : Chamber → reservedCut.Half) (i : IntervalChoice) (j : Chamber → QueryDepth paperPr paperH)
      (ω : PhysicalQueryIndices),
      let E := hTermAtoms D L φ
      let d := physicalDatum H L u i j ω
      E.Nonempty →
      (∏ b, ((if b ∈ E then atomQ blocks paperTail paperPP paperEP L b else 1 : ℕ) : ℝ)) ≤
        ((blockScale*L:ℕ):ℝ)^stageTau →
      ∀ (v : Slot) (z : ∀ b : {b // b ∈ E}, BlockFrame.BlockLabel paperM0 blocks paperTail L b),
      termOutsideDiagonal D L φ (sharpModelInput L B E d v) z ≤
        (1+scaleU blockScale M₀ Qc stageTau L) * C * (L:ℝ)^(-decay) *
          (datumPrice (mods L) E L (d v))^decay *
          (fibreDensity (mods L) E (sharpFibreLabel L E z) (d v).2.1 B (d v).2.2.2 (d v).2.2.1)^params.densityExponent) := by
  classical
  have hm : 1 ≤ M₀ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have hcl : 1 ≤ Qc := Nat.one_le_iff_ne_zero.mpr (prod_ne_zero_iff.mpr fun _ _ => NeZero.ne _)
  filter_upwards [eventually_scaleConditions blockScale M₀ Qc 1 0 0 (by norm_num [blockScale]) hm hcl,
    eventually_ge_atTop 2] with L hsc hL
  intro C hC hind B hB hY φ u i j ω E d hne hsmall v z
  let μ := crtRef blocks paperTail (prefix_pairwise (paper_pairwise L)) (productionData H).R.μ₀ (productionData H).R.μp L
  have hμ := crtRef_slotReflectionPositive blocks paperTail (prefix_pairwise (paper_pairwise L))
    (productionData H).R.μ₀ (productionData H).R.μp L (fun b => ((productionData H).R.rp₀ b).slot)
    (fun k => ((productionData H).R.rpp (paperTail L k) ((productionData H).S.p_prime L k)).slot)
  have hR3 := crtRef_squareAffineInvariant blocks paperTail (prefix_pairwise (paper_pairwise L))
    (productionData H).R.μ₀ (productionData H).R.μp L (productionData H).R.inv₀ (productionData H).R.invp
  have hmE := prod_ne_one_of_nonempty (mods L) (two_le_crtModuli (productionData H).S.m₀_eq (productionData H).S.pp_prime
    (productionData H).S.ep_pos (ThetaOne.paperAtomMap_paperBlockOf_surjective PaperNumbers.paperCell) (productionData H).S.p_prime L) hne
  have hcnd := physicalDatum_legal H L u i j ω v
  have hdvd : (d v).1 ∣ M₀ := hcnd.1
  have hD₀ : 1 ≤ (d v).1 := Nat.pos_of_dvd_of_pos hdvd hm
  have hcop (b) := Nat.Coprime.coprime_dvd_left hdvd (hcopM_of_data D L b)
  have hml : (d v).2.2.1 ≤ blockScale*L := hcnd.2.elim (fun h => h.le) (fun h => h.le.trans
    (Nat.le_mul_of_pos_left L (by norm_num [blockScale])))
  have hM : 1 ≤ (d v).2.2.1 := hcnd.2.elim (fun h => h ▸ Nat.mul_pos (by norm_num [blockScale]) (by omega)) (fun h => h ▸ by omega)
  obtain ⟨q,cl,hDE,hq,hcl',hcl₀,hclQ,hco,hqN⟩ :=
    (moduli_paper D paper_pairwise paperEP_parity (Qcl := Qc) le_rfl L _ E).resolve_right (not_lt_of_ge hsmall)
  have hpair := crtModuli_pairwise blocks (paper_pairwise L)
  rw [sharp_model_diagonal H L B φ d v z]
  have hchg : ¬ ((d v).1 * ∏ b ∈ E, mods L b = 1 ∧ (d v).2.2.1 = blockScale*L) := by
    intro h
    exact hmE (Nat.dvd_one.mp ⟨_,by rw [mul_comm] at h; exact h.1.symm⟩)
  refine changed_slot_bound_paper (mods L) (FiniteLaw.tensor μ) (tensor_slot_reflection_positive μ hμ)
    E (sharpFibreLabel L E z) hD₀ _ hcop hpair B hB.2 _ hM hL hcnd.2 hchg _
    (Yf := (productionData H).Y) (a := decay) (θ := params.densityExponent)
    (by norm_num [decay]) (by norm_num [params]) (by norm_num [params]) (zero_le_one.trans hC) hind ?_ ?_ ?_
  · intro T _
    exact hrest_block (T := paperTailPrimes) D (fun _ h => paperTailPrimes_mono h) (paperTailPrimes_prime L)
      (fun _ h => paperTailPrimes_large h) _ paper_pairwise E _ _ hml T
  · intro l F
    exact tensor_expect_stepMapOff (mods L) μ hR3 E (isSquare_leastSquare _)
      (leastSquare_step_conditions (mods L) (E := E) hD₀ hcop hpair).2.2.2 _ l F
  · exact lambda_pow_le_scaleU (mods L) E hsc (by omega) hm hDE hq hcl' hcl₀ hclQ hco hqN hdvd hcop hcnd.2

end Sarkozy.RecordInduction.Selected.Repair
