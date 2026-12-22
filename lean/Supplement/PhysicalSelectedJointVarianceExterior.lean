module

public import Supplement.PhysicalSelectedJointBackground
public import Sarkozy.Variance.RestorationBlocks
public import Supplement.PhysicalSelectedJointIndependent
public import Supplement.PhysicalSelectedJointNativeE1

/-! Replace the signed Gram exterior of a specified variance word by its
positive Gram exterior at the raw monomial price times its selection factor. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair

open Filter Finset Function Sarkozy.TheoremC Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor
  Sarkozy.MainAnchor Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.PartV Sarkozy.PaperFrame Sarkozy.DensityFibre
  Sarkozy.BlockSpecPaper Sarkozy.RecordInduction.BlockClosing Sarkozy.RecordInduction.Production
  Sarkozy.FourierArithmetic Sarkozy.Structured Sarkozy.Comparison Sarkozy.RecordExpansion Sarkozy.RecordExpansion.Choice
  Sarkozy.OpsVariance Sarkozy.Variance Sarkozy.Functional Sarkozy.DensityChain2 Sarkozy.DensityChain Sarkozy.IndexSupport
  Sarkozy.FirstStagePaper Sarkozy.MiddleRecords Sarkozy.EnvelopeInputs Sarkozy.EnvelopeEnergiesPaper Sarkozy.DensityUpgrade
  Sarkozy.TheoremCBlock Sarkozy.PartVRecords Sarkozy.EnvelopeSteps Sarkozy.ClassInputsPaper

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  {I : PrefixFamily hW hMR hFour A} {G : Refinement I.toFamily} {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (prefixOnly G) d)

local notation "DataH" => productionData H
local notation "blocks" => paperAtomMap blockMap
local notation "mods" => crtModuli paperM0 blocks paperTail
local notation "M₀" => modulus paperPr paperH
local notation "Qc" => cliqueConstant paperM0 paperEP
local notation "Fₗ" => blockLift paperM0 blocks paperTail
local notation "PI" => FiniteLaw.uniform PhysicalQueryIndices

private theorem averaged_const {J Ω X : Type} [Fintype J] [Fintype Ω] [Fintype X]
    (μ : FiniteLaw J) (ν : FiniteLaw Ω) (Z : (reservedCut.Half → X) → ℝ) (K : SlotMeasure X) :
    averagedCut μ ν (fun _ _ => Z) K = reservedCut.form K Z Z := by
  change μ.expect (fun _ => ν.expect (fun _ => reservedCut.form K Z Z)) = _
  rw [FiniteLaw.expect_const,FiniteLaw.expect_const]

private theorem whole_selected (L : ℕ) (B : Finset ℤ) (K : ∀ b,TheoremCBlock.AtomMeasure paperM0 blocks paperTail L b) :
    averagedCut physicalQueryLaw (PI) (physicalHalf H L B true (some ∅)) (tensorLaw K) = diagonalIntegral (tensorLaw K) (Fₗ L B) := by
  rw [show physicalHalf H L B true (some ∅) = fun _ _ => barHalf (Fₗ L B) from funext fun j => funext fun ω => physicalHalf_empty H L B j ω]
  exact (averaged_const physicalQueryLaw (PI) _ _).trans (form_barHalf_eq_diagonal _ _)

/-- With a fixed selected set, the Gram replacement costs its selection
monomial. The same density-linear error works for every selected set. -/
theorem physical_selection_background :
    ∃ c : ℝ,0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y (fun L B =>
      ∀ (E : Finset (ScaleAtom L)) (Q : ∀ b,TheoremCBlock.AtomMeasure paperM0 blocks paperTail L b) (p : ScaleAtom L → ℝ),
      (∀ b,IsPositiveRecord (Q b)) → (∀ b,mass (Q b) ≤ LargeSums.incPrice DataH L b) →
      (∀ b,RecordMoment (Q b) params.densityExponent) → (∀ b,0 ≤ p b) →
      (∀ b,mass (Q b)*((leastSquare (mods L b):ℕ):ℝ)^decay ≤ p b) →
      |diagonalIntegral (tensorLaw fun b => if b∈E then Q b else (productionData H).GB.N L b) (Fₗ L B) -
        diagonalIntegral (tensorLaw fun b => if b∈E then Q b else (productionData H).GB.N₀ L b) (Fₗ L B)| ≤
      (((1+scaleU blockScale M₀ Qc stageTau L)*(productionData H).Y L B)*(∏ b∈E,p b))*(productionData H).GB.Rerr+remainder c L B) := by
  classical
  obtain ⟨c,hc,ht⟩ := production_gram_error_selections_on H (fun _ _ => True)
  refine ⟨c,hc,?_⟩
  filter_upwards [ht] with L hL
  intro C hC hi B hB hY E Q p hQ hr hm hp hcnd
  have h := (hL C hC hi B hB hY true (some ∅) Q p hQ hr (fun b _ => hm b) hp hcnd).2
    (fun b => decide (b∈E)) (fun _ _ => trivial)
  simp only [decide_eq_true_eq,whole_selected,physicalInterval,ite_true,Option.map_some,intervalPrice,card_empty,pow_zero,mul_one] at h
  have hprod : (∏ b,if b∈E then p b else 1) = ∏ b∈E,p b := by rw [←prod_filter]; simp
  rw [hprod] at h
  exact h

private theorem recordMoment_nonneg_smul {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] (K : SlotMeasure X)
    {θ s : ℝ} (hmass : mass K=1) (hm : RecordMoment K θ) : RecordMoment (s • K) θ := by
  have hweight : mass (s • K)=s := by change s*mass K=s;rw [hmass,mul_one]
  intro h
  have hpos : 0<s := hweight ▸ h
  obtain ⟨μ,hμ,hLp⟩ := hm (hmass ▸ zero_lt_one)
  refine ⟨μ,fun z => ?_,hLp⟩
  rw [hμ z,hmass,div_one,hweight,EnvelopeSteps.lawDensity_smul,mul_div_cancel_left₀ _ hpos.ne']

private theorem raw_bounds (L : ℕ) (b : ScaleAtom L) :
    0 ≤ LargeSums.incPrice DataH L b ∧ ∀ t e,(productionData H).CL.πt L b t e ≤ LargeSums.incPrice DataH L b := by
  let p := (productionData H).CL.π L
  have hp (b t e) : 0 ≤ p b t e := mul_nonneg ((productionData H).CL.πt_nonneg L b t e) ((productionData H).selectionFactor_nonneg L b)
  have hs : 0 ≤ symTotal p b := sum_nonneg fun t _ => hp b t .sym
  have ha : 0 ≤ skewTotal p b := sum_nonneg fun t _ => hp b t .skew
  have hL := TheoremCBlock.Structured.envPriceL_nonneg DataH L b
  have hR := TheoremCBlock.Structured.envPriceR_nonneg DataH L b
  constructor
  · exact add_nonneg (add_nonneg (add_nonneg hs ha) hL) hR
  · intro t e
    have he : (productionData H).CL.πt L b t e ≤ p b t e := le_mul_of_one_le_right ((productionData H).CL.πt_nonneg ..)
      ((productionData H).one_le_selectionFactor (by norm_num [decay]) L b)
    apply he.trans
    unfold LargeSums.incPrice
    change p b t e ≤ symTotal p b+skewTotal p b+_+_
    cases e with
    | sym =>
      have hh : p b t .sym ≤ symTotal p b := single_le_sum (fun t _ => hp b t .sym) (mem_univ t)
      linarith only [hh,ha,hL,hR]
    | skew =>
      have hh : p b t .skew ≤ skewTotal p b := single_le_sum (fun t _ => hp b t .skew) (mem_univ t)
      linarith only [hh,hs,hL,hR]

/-- The physical weighted signed-exterior change for every comparison word
whose selected records have unit price and uniform marginals. -/
theorem priced_word_exterior :
    ∃ c : ℝ,0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y (fun L B =>
      ∀ (ω : Choice ((productionData H).CL.T L)) (K : ∀ b,TheoremCBlock.AtomMeasure paperM0 blocks paperTail L b),
      (∀ b∈Choice.support ω,IsPositiveRecord (K b) ∧ mass (K b)=1 ∧ RecordMoment (K b) params.densityExponent) →
      let E := Choice.support ω
      let γ := monomial ((productionData H).CL.πt L) ω
      |γ*diagonalIntegral (tensorLaw (onBlocks E K ((productionData H).GB.N L))) (Fₗ L B)-
       γ*diagonalIntegral (tensorLaw (onBlocks E K ((productionData H).GB.N₀ L))) (Fₗ L B)| ≤
      (((1+scaleU blockScale M₀ Qc stageTau L)*(productionData H).Y L B)*monomial ((productionData H).CL.π L) ω)*(productionData H).GB.Rerr+remainder c L B) := by
  classical
  obtain ⟨c,hc,ht⟩ := physical_selection_background H
  refine ⟨c,hc,?_⟩
  filter_upwards [ht] with L hL
  intro C hC hi B hB hY ω K hK E γ
  let s (b : ScaleAtom L) := entryPrice ((productionData H).CL.πt L b) (ω b)
  let p (b : ScaleAtom L) := entryPrice ((productionData H).CL.π L b) (ω b)
  let Q (b : ScaleAtom L) := if b∈E then s b • K b else 0
  have hs b : 0 ≤ s b := entryPrice_nonneg ((productionData H).CL.πt_nonneg L b) (ω b)
  have hp b : 0 ≤ p b := entryPrice_nonneg (fun t e => mul_nonneg ((productionData H).CL.πt_nonneg L b t e)
    ((productionData H).selectionFactor_nonneg L b)) (ω b)
  have hmass (b) (hb : b∈E) : mass (Q b)=s b := by
    simp only [Q,hb,ite_true];change s b*mass (K b)=s b;rw [(hK b hb).2.1,mul_one]
  have hQ b : IsPositiveRecord (Q b) := by
    by_cases hb : b∈E
    · simp only [Q,hb,ite_true];exact isPositiveRecord_smul (hK b hb).1 (hs b)
    · simp only [Q,hb,ite_false];exact isPositiveRecord_zero
  have hr b : mass (Q b) ≤ LargeSums.incPrice DataH L b := by
    by_cases hb : b∈E
    · obtain ⟨t,e,he⟩ := exists_of_mem_support (D:=DataH) ω hb
      simp only [hmass b hb,s,he];exact (raw_bounds H L b).2 t e
    · simp only [Q,hb,ite_false];exact (raw_bounds H L b).1
  have hm b : RecordMoment (Q b) params.densityExponent := by
    by_cases hb : b∈E
    · simp only [Q,hb,ite_true];exact recordMoment_nonneg_smul (K b) (hK b hb).2.1 (hK b hb).2.2
    · simp only [Q,hb,ite_false];exact fun h => False.elim (lt_irrefl 0 h)
  have hsel := hselF_of_parity DataH (prefix_pairwise (paper_pairwise L))
    (parity_blockPaperStandingAt _ decay (by norm_num [decay]) recordIndex) (hsel_blockPaperStandingAt _ decay (by norm_num [decay]) recordIndex) L
  have hcnd b : mass (Q b)*((leastSquare (mods L b):ℕ):ℝ)^decay ≤ p b := by
    by_cases hb : b∈E
    · obtain ⟨t,e,he⟩ := exists_of_mem_support (D:=DataH) ω hb
      simp only [hmass b hb,s,p,he];exact mul_le_mul_of_nonneg_left (hsel b) ((productionData H).CL.πt_nonneg L b t e)
    · simp only [Q,hb,ite_false,show mass (0 : TheoremCBlock.AtomMeasure paperM0 blocks paperTail L b)=0 from rfl,zero_mul];exact hp b
  have h := hL C hC hi B hB hY E Q p hQ hr hm hp hcnd
  have he (O : ∀ b,TheoremCBlock.AtomMeasure paperM0 blocks paperTail L b) :
      diagonalIntegral (tensorLaw fun b => if b∈E then Q b else O b) (Fₗ L B)=γ*diagonalIntegral (tensorLaw (onBlocks E K O)) (Fₗ L B) := by
    have e : (fun b => if b∈E then Q b else O b) = fun b => s b • onBlocks E K O b := by
      funext b
      by_cases hb : b∈E
      · simp only [Q,onBlocks,hb,ite_true]
      · simp only [Q,onBlocks,hb,ite_false,s,eq_none_of_not_mem_support' hb,entryPrice,one_smul]
    rw [e,tensorLaw_smul];rfl
  have hmon : (∏ b∈E,p b)=monomial ((productionData H).CL.π L) ω := by
    change _ = ∏ b,p b
    exact prod_subset (subset_univ E) (fun b _ hb => by simp only [p,eq_none_of_not_mem_support' hb,entryPrice])
  rwa [he,he,hmon] at h

/-- The selected reserved-cut diagonals with the positive Gram law at every
unselected atom of the same physical word. -/
noncomputable def positiveDiagonal (L : ℕ) (B : Finset ℤ) (ω : Choice ((productionData H).CL.T L)) : ℝ :=
  diagonalIntegral (tensorLaw (onBlocks (Choice.support ω)
    (fun b => reservedCut.diagonalLaw (envM (productionData H) L ω b)) ((productionData H).GB.N₀ L))) (Fₗ L B)

section Native

variable (U : UpperRecordInputs hW A) {G₀ : Refinement (U.toPrefix (hMR := hMR) (hFour := hFour) ChosenMiddle.prices).toFamily}
  (H₀ : ComplementBounds (I := (U.toPrefix (hMR := hMR) (hFour := hFour) ChosenMiddle.prices).toFamily)
    (prefixOnly (I := U.toPrefix (hMR := hMR) (hFour := hFour) ChosenMiddle.prices) G₀) d)

/-- The actual independent halves on a native variance word obey the full
two-sided exterior replacement, paid at its cooked monomial. -/
theorem physical_native_independent_exterior :
    ∃ c : ℝ,0 ≤ c ∧ Param.AtCounterexamples params (productionData H₀).Y (fun L B =>
      ∀ (ω : Choice ((productionData H₀).CL.T L)),NativeVarianceWord (hMR:=hMR) (hFour:=hFour) U L ω →
      let D₀ := productionData H₀
      let γ := monomial (D₀.CL.πt L) ω
      let m := envM D₀ L ω
      |γ*varJ D₀ L B ω m-γ*varJ0 D₀ L B ω m| ≤
        (((1+scaleU blockScale M₀ Qc stageTau L)*D₀.Y L B)*monomial (D₀.CL.π L) ω)*D₀.GB.Rerr+remainder c L B) := by
  obtain ⟨c,hc,ht⟩ := priced_word_exterior H₀
  refine ⟨c,hc,?_⟩
  filter_upwards [ht] with L hL
  intro C hC hi B hB hY ω hw D₀ γ m
  let K (b : ScaleAtom L) := indepLaw reservedCut (m b)
  have hK (b) (hb : b∈Choice.support ω) : IsPositiveRecord (K b) ∧ mass (K b)=1 ∧ RecordMoment (K b) params.densityExponent := by
    obtain ⟨t,e,he⟩ := exists_of_mem_support (D:=D₀) ω hb
    exact physical_independent_record reservedCut (m b) (envM_nonneg L ω b) (D₀.CL.D L b t e) (diagonalLaw_envM he)
      (D₀.CL.D_prob L b t e) (D₀.CL.D_unif L b t e)
      ((nativeVariancePool (hMR:=hMR) (hFour:=hFour) U L b).moment t (hw b t e he) e)
  exact hL C hC hi B hB hY ω K hK

/-- The same exterior price controls the actual reserved diagonal in the other
term of the variance difference. -/
theorem physical_native_diagonal_exterior :
    ∃ c : ℝ,0 ≤ c ∧ Param.AtCounterexamples params (productionData H₀).Y (fun L B =>
      ∀ (ω : Choice ((productionData H₀).CL.T L)),NativeVarianceWord (hMR:=hMR) (hFour:=hFour) U L ω →
      let D₀ := productionData H₀
      let γ := monomial (D₀.CL.πt L) ω
      let m := envM D₀ L ω
      |γ*varDiag D₀ L B ω m-γ*positiveDiagonal H₀ L B ω| ≤
        (((1+scaleU blockScale M₀ Qc stageTau L)*D₀.Y L B)*monomial (D₀.CL.π L) ω)*D₀.GB.Rerr+remainder c L B) := by
  obtain ⟨c,hc,ht⟩ := priced_word_exterior H₀
  refine ⟨c,hc,?_⟩
  filter_upwards [ht] with L hL
  intro C hC hi B hB hY ω hw D₀ γ m
  let K (b : ScaleAtom L) := reservedCut.diagonalLaw (m b)
  have hK (b) (hb : b∈Choice.support ω) : IsPositiveRecord (K b) ∧ mass (K b)=1 ∧ RecordMoment (K b) params.densityExponent := by
    obtain ⟨t,e,he⟩ := exists_of_mem_support (D:=D₀) ω hb
    have eq : K b = D₀.CL.D L b t e := diagonalLaw_envM he
    rw [eq]
    exact ⟨⟨(D₀.CL.D_prob L b t e).1,D₀.CL.D_unif L b t e⟩,(D₀.CL.D_prob L b t e).2,
      (nativeVariancePool (hMR:=hMR) (hFour:=hFour) U L b).moment t (hw b t e he) e⟩
  exact hL C hC hi B hB hY ω K hK

end Native

end Sarkozy.RecordInduction.Selected.Repair
