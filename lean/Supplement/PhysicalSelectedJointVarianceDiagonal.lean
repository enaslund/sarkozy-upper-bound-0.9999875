module

public import Supplement.PhysicalSelectedJointVarianceExterior

/-! On every native selection the positive Gram correction is confined to the
fixed prefix. Its full expansion therefore obeys the selected E1 price. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair

open Filter Finset Function Sarkozy.TheoremC Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor
  Sarkozy.MainAnchor Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.PartV Sarkozy.PaperFrame Sarkozy.DensityFibre
  Sarkozy.BlockSpecPaper Sarkozy.RecordInduction.BlockClosing Sarkozy.RecordInduction.Production
  Sarkozy.FourierArithmetic Sarkozy.Structured Sarkozy.Comparison Sarkozy.RecordExpansion Sarkozy.RecordExpansion.Choice
  Sarkozy.OpsVariance Sarkozy.Variance Sarkozy.Functional Sarkozy.DensityChain2 Sarkozy.DensityChain Sarkozy.IndexSupport
  Sarkozy.FirstStagePaper Sarkozy.MiddleRecords Sarkozy.EnvelopeInputs Sarkozy.EnvelopeEnergiesPaper Sarkozy.DensityUpgrade
  Sarkozy.TheoremCBlock Sarkozy.PartVRecords Sarkozy.EnvelopeSteps Sarkozy.ClassInputsPaper Sarkozy.BracketEnergy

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

private theorem native_diag_selected {L : ℕ} {ω : Choice ((productionData H).CL.T L)}
    (hw : NativeVarianceWord (hMR:=hMR) (hFour:=hFour) U L ω) (b : ScaleAtom L)
    (hb : b∈Choice.support ω) :
    let K := reservedCut.diagonalLaw (envM (productionData H) L ω b)
    IsPositiveRecord K ∧ mass K=1 ∧ ∀ hv : 0<totalVariation (lawDensity K),
      MixedLpBound (variationLaw _ hv) (72/params.densityExponent) 1 := by
  let D := productionData H
  obtain ⟨t,e,ht⟩ := exists_of_mem_support (D:=D) ω hb
  intro K
  have he : K=D.CL.D L b t e := diagonalLaw_envM ht
  rw [he]
  have hp := D.CL.D_prob L b t e
  have hu := D.CL.D_unif L b t e
  have hm : RecordMoment (D.CL.D L b t e) params.densityExponent := (nativeVariancePool (hMR:=hMR) (hFour:=hFour) U L b).moment t (hw b t e ht) e
  refine ⟨⟨hp.1,hu⟩,hp.2,?_⟩
  intro hv
  obtain ⟨μ,hμ,hLp⟩ := hm (hp.2 ▸ zero_lt_one)
  have htv : totalVariation (lawDensity (D.CL.D L b t e))=mass (D.CL.D L b t e) := sum_abs_lawDensity_eq_mass _ hp.1
  have eq : variationLaw _ hv = μ := by
    apply FiniteLaw.ext
    intro z
    change |lawDensity _ z| / totalVariation _ = μ.weight z
    rw [hμ,htv,abs_of_nonneg (lawDensity_nonneg_of_isNonneg hp.1 _)]
  rwa [eq]

set_option maxRecDepth 8192 in
set_option exponentiation.threshold 1024 in
set_option linter.constructorNameAsVariable false in
/-- The positive diagonal on any eligible word, at the conductor of its
selected sites and the true total positive Gram price. -/
theorem physical_native_positive_diagonal :
    ∃ c : ℝ,0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y (fun L B =>
      ∀ ω : Choice ((productionData H).CL.T L),IsSelection ω →
      NativeVarianceWord (hMR:=hMR) (hFour:=hFour) U L ω →
      let D := productionData H
      |positiveDiagonal H L B ω| ≤ (((1+scaleU blockScale M₀ Qc stageTau L)*D.Y L B+
          c*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B)*selProd D L ω)*Real.exp D.GB.U₀) := by
  classical
  obtain ⟨c,hc,ht⟩ := physical_plain_small H
  refine ⟨c,hc,?_⟩
  filter_upwards [ht,physicalPrefix_small U H] with L hL hpre
  intro C hC hi B hB hY ω hsel hw D
  let X := Choice.support ω
  let f (b : ScaleAtom L) := decide (b∈X)
  let K (b : ScaleAtom L) := if b∈X then reservedCut.diagonalLaw (envM D L ω b) else 0
  let price := selectionFactor decay paperTail D.S.selPre L
  let F := Fₗ L B
  let main := (1+scaleU blockScale M₀ Qc stageTau L)*D.Y L B
  let err := c*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B
  have hγ := (Param.counterexample_pos params hC hY).le
  have hu : 0 ≤ 1+scaleU blockScale M₀ Qc stageTau L := by linarith [scaleU_nonneg blockScale M₀ Qc stageTau L]
  have he : 0 ≤ err := mul_nonneg (mul_nonneg hc (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (density_nonneg _ _)
  have hmain : 0 ≤ main+err := add_nonneg (mul_nonneg hu hγ) he
  have hselF := hselF_of_parity D (prefix_pairwise (paper_pairwise L))
    (parity_blockPaperStandingAt _ decay (by norm_num [decay]) recordIndex) (hsel_blockPaperStandingAt _ decay (by norm_num [decay]) recordIndex) L
  have hselected (b : ScaleAtom L) (hb : b∈X) :
      IsPositiveRecord (K b) ∧ mass (K b)=1 ∧ ∀ hv : 0<totalVariation (lawDensity (K b)),
        MixedLpBound (variationLaw _ hv) (72/params.densityExponent) 1 := by
    simp only [K,hb,ite_true]
    exact native_diag_selected U H hw b hb
  have hK (b : ScaleAtom L) : (∑ z,|lawDensity (K b) z|)*((leastSquare (mods L b):ℕ):ℝ)^decay ≤ price b := by
    by_cases hx : b∈X
    · rw [sum_abs_lawDensity_eq_mass _ (hselected b hx).1.1,(hselected b hx).2.1,one_mul]
      exact hselF b
    · simp only [K,hx,ite_false,show ∀ x,lawDensity (0 : TheoremCBlock.AtomMeasure paperM0 blocks paperTail L b) x=0 from fun _ => rfl,abs_zero,sum_const_zero,zero_mul]
      exact D.selectionFactor_nonneg L b
  have hcap : (∏ b,if f b then price b else 1)=selProd D L ω := by
    simp [f,selProd,X,price]
  have hCX : 0 ≤ selProd D L ω := prod_nonneg fun b _ => D.selectionFactor_nonneg L b
  let R := recLaw D L
  let O := D.R.law paperTail L
  have hR (b : ScaleAtom L) : (∑ z,|lawDensity (R b) z|)*((leastSquare (mods L b):ℕ):ℝ)^decay ≤ D.GB.uprice L b :=
    recLaw_price_le D L b (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hselF b)
  have htail (j : PaperJt L) : Sum.inr j ∉ X := by
    intro hj
    obtain ⟨t,e,eq⟩ := exists_of_mem_support (D:=D) ω hj
    exact notMem_empty _ (hw (.inr j) t e eq)
  have hrep : (onBlocks X (fun b => reservedCut.diagonalLaw (envM D L ω b)) (D.GB.N₀ L)) =
      fun b => if f b then K b else O b+R b := by
    funext b
    simp only [onBlocks,f,decide_eq_true_eq,K]
    by_cases hb : b∈X
    · simp [hb]
    · simp only [hb,ite_false];exact N₀_eq D L b
  let V (g) := selectionVariation L (termSet f g) (BracketEnergy.termLaw D L K f g)
  let W (g : ScaleAtom L → Bool) := ∏ b,if g b then D.GB.uprice L b else 1
  have hterm (g : ScaleAtom L → Bool) (hg : g∈validChoices f) :
      |multilinearIntegral (tensorLaw fun b => if f b then K b else if g b then R b else O b) (fun _ => F)| ≤ ((main+err)*selProd D L ω)*W g+0 := by
    let T := termSet f g
    let Λ := BracketEnergy.termLaw D L K f g
    have hW : 0 ≤ W g := prod_nonneg fun b _ => by split_ifs <;> first | exact uprice_nonneg D L b | exact zero_le_one
    have hW' : 0 ≤ ((main+err)*selProd D L ω)*W g := mul_nonneg (mul_nonneg hmain hCX) hW
    rw [add_zero]
    change |diagonalIntegral (tensorLaw Λ) F| ≤ _
    by_cases ht : ∃ j : PaperJt L,g (.inr j)=true
    · obtain ⟨j,hj⟩ := ht
      have hz : Λ (.inr j)=0 := by
        simp only [Λ,BracketEnergy.termLaw,f,htail j,decide_false,Bool.false_eq_true,ite_false,hj,ite_true]
        change (∑ i : Empty, D.GB.κu L (.inr j) i)=0
        exact sum_of_isEmpty _
      rw [tensorLaw_eq_zero_of_factor Λ (.inr j) hz]
      simpa only [diagonalIntegral,multilinearIntegral,LinearMap.zero_apply,abs_zero] using hW'
    have hpre' (j : PaperJt L) : Sum.inr j∉T := by
      simp only [T,termSet,mem_filter,mem_univ,true_and,f,decide_eq_true_eq,htail j,false_or]
      exact fun h => ht ⟨j,h⟩
    have hnon : T.Nonempty := by
      obtain ⟨b,hb⟩ := (support_nonempty_iff ω).mpr hsel.1
      exact ⟨b,mem_filter.mpr ⟨mem_univ _,Or.inl (decide_eq_true hb)⟩⟩
    have hh (b : ScaleAtom L) (hb : b∈T) :
        IsPositiveRecord (Λ b) ∧ ∀ hv : 0<totalVariation (lawDensity (Λ b)),
          MixedLpBound (variationLaw _ hv) (72/params.densityExponent) 1 := by
      simp only [T,termSet,mem_filter,mem_univ,true_and] at hb
      by_cases hx : b∈X
      · simp only [Λ,BracketEnergy.termLaw,f,hx,decide_true,ite_true]
        exact ⟨(hselected b hx).1,(hselected b hx).2.2⟩
      · have hg' := hb.resolve_left (by simp [f,hx])
        simp only [Λ,BracketEnergy.termLaw,f,hx,decide_false,Bool.false_eq_true,ite_false,hg',ite_true]
        exact ⟨isPositiveRecord_recLaw D L b,production_reserved_moments H L b⟩
    have hx := hL C hC hi B hB hY T Λ hnon (fun b hb => (hh b hb).1) (fun b hb => (hh b hb).2)
      (termLaw_off D L K f g) (hpre T hpre')
    simp only [validChoices,mem_filter,mem_univ,true_and] at hg
    have hp := termPrice_le D L (paper_pairwise L) K price f g
      (by simp only [validChoices,mem_filter,mem_univ,true_and];exact hg) hK hR
    rw [hcap] at hp
    have hr : 1 ≤ ((stepR (mods L) T 1:ℕ):ℝ)^decay :=
      Real.one_le_rpow (by exact_mod_cast (leastSquare_pos _ : 1 ≤ stepR (mods L) T 1)) (by norm_num [decay])
    have hv : 0 ≤ V g := prod_nonneg fun b _ => sum_nonneg fun _ _ => abs_nonneg _
    have h := residue_price_absorb hv hr hp hu (m:=1) zero_le_one hγ he
    simp only [mul_one] at h
    exact hx.trans (h.trans_eq (mul_assoc _ _ _).symm)
  have hs := abs_multilinear_bracket0_le f K O R (fun _ => F) (D.GB.uprice L) (uprice_nonneg D L)
    (D.GB.U₀_total L) (mul_nonneg hmain hCX) (fun _ => 0) hterm
  dsimp only [positiveDiagonal]
  rw [hrep]
  change |multilinearIntegral (tensorLaw fun b => if f b then K b else O b+R b) (fun _ => F)| ≤ ((main+err)*selProd D L ω)*Real.exp D.GB.U₀
  simpa only [sum_const_zero,add_zero] using hs

end Sarkozy.RecordInduction.Selected.Repair
