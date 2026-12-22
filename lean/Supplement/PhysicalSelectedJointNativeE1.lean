module

public import Supplement.PhysicalSelectedJointE1
public import Sarkozy.OpsVariance.RestorationBridge

/-! The reference-outside E1 input of the variance gain on every native fold or
matching word. Its selected support is contained in the fixed prefix. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair

open Filter Finset Function Sarkozy.TheoremC Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor
  Sarkozy.MainAnchor Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.PartV Sarkozy.PaperFrame Sarkozy.DensityFibre
  Sarkozy.BlockSpecPaper Sarkozy.RecordInduction.BlockClosing Sarkozy.RecordInduction.Production
  Sarkozy.BracketEnergy Sarkozy.EnvelopeEnergiesPaper Sarkozy.FourierArithmetic Sarkozy.Structured
  Sarkozy.DensityChain Sarkozy.DensityChain2 Sarkozy.IndexSupport Sarkozy.EnvelopeInputs Sarkozy.Functional
  Sarkozy.EnvelopeSteps Sarkozy.Comparison Sarkozy.RecordExpansion Sarkozy.RecordExpansion.Choice
  Sarkozy.OpsVariance Sarkozy.Variance Sarkozy.TheoremCBlock Sarkozy.MainFinal Sarkozy.DensityUpgrade
open scoped Topology

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A) {G : Refinement (U.toPrefix (hMR := hMR) (hFour := hFour) ChosenMiddle.prices).toFamily}
  {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (I := (U.toPrefix (hMR := hMR) (hFour := hFour) ChosenMiddle.prices).toFamily)
    (prefixOnly (I := U.toPrefix (hMR := hMR) (hFour := hFour) ChosenMiddle.prices) G) d)

local notation "blocks" => paperAtomMap blockMap
local notation "mods" => crtModuli paperM0 blocks paperTail
local notation "M₀" => modulus paperPr paperH
local notation "Qc" => cliqueConstant paperM0 paperEP
local notation "Fₗ" => blockLift paperM0 blocks paperTail

private theorem variationMoment {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] (K : SlotMeasure X)
    (hp : IsProbability K) (ht : RecordMoment K params.densityExponent) (hv : 0 < totalVariation (lawDensity K)) :
    MixedLpBound (variationLaw (lawDensity K) hv) (72/params.densityExponent) 1 := by
  have hm : mass K = 1 := hp.2
  have htv : totalVariation (lawDensity K) = mass K := sum_abs_lawDensity_eq_mass K hp.1
  obtain ⟨μ,hμ,hs⟩ := ht (by rw [hm]; exact zero_lt_one)
  have he : variationLaw _ hv = μ := by
    apply FiniteLaw.ext
    intro z
    change |lawDensity K z| / totalVariation (lawDensity K) = μ.weight z
    rw [hμ,htv,abs_of_nonneg (lawDensity_nonneg_of_isNonneg hp.1 _)]
  rwa [he]

private theorem sum_prefix_product {P T : Type} [Fintype P] [Fintype T] [DecidableEq P] [DecidableEq T]
    (E : Finset (P ⊕ T)) (q : P ⊕ T → ℝ) (hP : ∀ b,1 ≤ q (.inl b)) (hT : ∀ j,Sum.inr j ∉ E) :
    (∏ b,if b ∈ E then q b else 1) ≤ ∏ b,q (.inl b) := by
  rw [Fintype.prod_sum_type]
  simp only [hT,ite_false,prod_const_one,mul_one]
  apply prod_le_prod₀
  · intro b _
    split_ifs <;> first | exact zero_le_one.trans (hP b) | exact zero_le_one
  · intro b _
    split_ifs <;> first | exact le_rfl | exact hP b

include U H in
/-- The selection conductor of every prefix subset is below the small-union threshold
uniformly at sufficiently large scales. -/
theorem physicalPrefix_small :
    ∀ᶠ L in atTop,∀ E : Finset (ScaleAtom L),(∀ j : PaperJt L,Sum.inr j ∉ E) →
    (∏ b,((if b ∈ E then atomQ blocks paperTail paperPP paperEP L b else 1 : ℕ):ℝ)) ≤
      ((blockScale*L:ℕ):ℝ)^stageTau := by
  let M := ∏ b : PartVLaws.PaperAtom Blk,(atomQ blocks paperTail paperPP paperEP 0 (.inl b):ℝ)
  filter_upwards [(tendsto_scaleN (by norm_num [blockScale] : 1 ≤ blockScale)).eventually
    (scale_eventually_le_rpow M (by norm_num [stageTau] : 0 < stageTau))] with L hL
  intro E hT
  let q (b : ScaleAtom L) := (atomQ blocks paperTail paperPP paperEP L b:ℝ)
  have hP (b : PartVLaws.PaperAtom Blk) : 1 ≤ q (.inl b) := E1Closure.one_le_atomQR (productionData H) L (.inl b)
  simp only [Nat.cast_ite,Nat.cast_one]
  apply (sum_prefix_product E q hP hT).trans
  exact hL

/-- Every selected old fold or matching lies in a class-three prefix block. -/
theorem nativeVarianceWord_small :
    ∀ᶠ L in atTop,∀ ω : Choice ((productionData H).CL.T L),
    NativeVarianceWord (hMR := hMR) (hFour := hFour) U L ω →
    (∏ b,((if b ∈ Choice.support ω then atomQ blocks paperTail paperPP paperEP L b else 1 : ℕ):ℝ)) ≤
      ((blockScale*L:ℕ):ℝ)^stageTau := by
  filter_upwards [physicalPrefix_small (hMR := hMR) (hFour := hFour) U H] with L hL
  intro ω hw
  apply hL
  intro j hj
  obtain ⟨t,e,ht⟩ := exists_of_mem_support (D := productionData H) ω hj
  exact notMem_empty _ (hw (.inr j) t e ht)

noncomputable def nativeReferenceDiagonal (L : ℕ) (ω : Choice ((productionData H).CL.T L)) :=
  let X := Choice.support ω
  diagFam reservedCut ((productionData H).R.law paperTail L) X X (envM (productionData H) L ω)

/-- E1 on the actual native reserved diagonals with reference outside, at the full
selection factor and one common density-linear error for every eligible word. -/
theorem nativeReferenceDiagonal_bound :
    ∃ c : ℝ,0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y (fun L B =>
      ∀ ω : Choice ((productionData H).CL.T L), IsSelection ω →
      NativeVarianceWord (hMR := hMR) (hFour := hFour) U L ω →
      diagonalIntegral (tensorLaw (nativeReferenceDiagonal U H L ω)) (Fₗ L B) ≤
      (1+scaleU blockScale M₀ Qc stageTau L)*(∏ b ∈ Choice.support ω,
        TheoremCBlock.selectionFactor decay paperTail (productionData H).S.selPre L b)*(productionData H).Y L B +
        c*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B) := by
  classical
  obtain ⟨c,hc,ht⟩ := physical_plain_small H
  refine ⟨c,hc,?_⟩
  filter_upwards [ht,nativeVarianceWord_small U H] with L hL hmax
  intro C hC hi B hB hY ω hsel hw
  let E := Choice.support ω
  let K := nativeReferenceDiagonal U H L ω
  have hrecord (b) (hb : b ∈ E) :
      IsProbability (K b) ∧ HasUniformSlotMarginals (K b) ∧ RecordMoment (K b) params.densityExponent := by
    obtain ⟨t,e,ht⟩ := exists_of_mem_support (D := productionData H) ω hb
    have he : K b = (productionData H).CL.D L b t e := by
      dsimp only [K,nativeReferenceDiagonal,diagFam]
      rw [ite_eq_left hb]
      exact diagonalLaw_envM ht
    rw [he]
    exact ⟨(productionData H).CL.D_prob L b t e,(productionData H).CL.D_unif L b t e,
      (nativeVariancePool (hMR := hMR) (hFour := hFour) U L b).moment t (hw b t e ht) e⟩
  have hoff (b) (hb : b ∉ E) : K b = (productionData H).R.law paperTail L b := by
    dsimp only [K,nativeReferenceDiagonal,diagFam]
    rw [ite_eq_right hb,ite_eq_right hb]
  have h := hL C hC hi B hB hY E K (support_nonempty_iff ω |>.mpr hsel.1)
    (fun b hb => ⟨(hrecord b hb).1.1,(hrecord b hb).2.1⟩)
    (fun b hb => variationMoment _ (hrecord b hb).1 (hrecord b hb).2.2) hoff (hmax ω hw)
  have hvar : selectionVariation L E K = 1 := by
    apply prod_eq_one
    intro b _
    exact (sum_abs_lawDensity_eq_mass (K b.val) (hrecord b.val b.property).1.1).trans (hrecord b.val b.property).1.2
  have ha : 0 ≤ decay := by norm_num [decay]
  have hfactor := hselF_of_parity (productionData H) (prefix_pairwise (paper_pairwise L))
    (parity_blockPaperStandingAt _ decay ha recordIndex) (hsel_blockPaperStandingAt _ decay ha recordIndex) L
  have hstep : ((stepR (mods L) E 1:ℕ):ℝ)^decay ≤
      ∏ b ∈ E,TheoremCBlock.selectionFactor decay paperTail (productionData H).S.selPre L b := by
    rw [stepR_rpow_eq_prod_coprime _ (crtModuli_pairwise blocks (paper_pairwise L))]
    exact prod_le_prod₀ (fun b _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) (fun b _ => hfactor b)
  rw [hvar,one_mul] at h
  have hz := scaleU_nonneg blockScale M₀ Qc stageTau L
  have hmain := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hstep (by linarith only [hz] :
    0 ≤ 1+scaleU blockScale M₀ Qc stageTau L)) (Param.counterexample_pos params hC hY).le
  exact ((le_abs_self _).trans h).trans (add_le_add hmain le_rfl)

end Sarkozy.RecordInduction.Selected.Repair
