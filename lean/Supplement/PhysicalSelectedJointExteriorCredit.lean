module

public import Supplement.PhysicalSelectedJointParityAllocation
public import Sarkozy.OpsVariance.Background

/-! The independent-half variance integral splits exactly into its reference
value and a sum of nonnegative terms with at least one exterior Gram record.
The spectral restoration of each native word spends only its reference value. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair

open Filter Finset Function Sarkozy.TheoremC Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor
  Sarkozy.MainAnchor Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.PartV Sarkozy.PaperFrame Sarkozy.DensityFibre
  Sarkozy.BlockSpecPaper Sarkozy.RecordInduction.BlockClosing Sarkozy.FourierArithmetic Sarkozy.Structured
  Sarkozy.Comparison Sarkozy.RecordExpansion Sarkozy.RecordExpansion.Choice Sarkozy.OpsVariance Sarkozy.Variance
  Sarkozy.Functional Sarkozy.DensityChain2 Sarkozy.DensityChain Sarkozy.IndexSupport Sarkozy.FirstStagePaper
  Sarkozy.MiddleRecords Sarkozy.EnvelopeInputs Sarkozy.EnvelopeEnergiesPaper Sarkozy.DensityUpgrade
  Sarkozy.TheoremCBlock Sarkozy.PartVRecords Sarkozy.EnvelopeSteps Sarkozy.ClassInputsPaper ChosenMiddle

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A) {G : Refinement (U.toPrefix (hMR := hMR) (hFour := hFour) prices).toFamily}
  {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (I := (U.toPrefix (hMR := hMR) (hFour := hFour) prices).toFamily)
    (prefixOnly (I := U.toPrefix (hMR := hMR) (hFour := hFour) prices) G) d)

local notation "blocks" => paperAtomMap blockMap
local notation "Fₗ" => blockLift paperM0 blocks paperTail
local notation "M₀" => modulus paperPr paperH
local notation "Qc" => cliqueConstant paperM0 paperEP

set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 1024
set_option maxRecDepth 8192
set_option linter.constructorNameAsVariable false

/-- Independent copies of the selected halves with the selected family's
reference laws on every exterior block. -/
noncomputable def nativeIndependentFamily (L : ℕ) (ω : Choice ((productionData H).CL.T L)) :=
  onBlocks (Choice.support ω) (fun b => indepLaw reservedCut (envM (productionData H) L ω b))
    ((productionData H).R.law paperTail L)

/-- All exterior positive Gram tags. At an already selected site this
increment vanishes. -/
noncomputable def exteriorGramFamily (L : ℕ) (ω : Choice ((productionData H).CL.T L)) :=
  open Classical in fun b => if b ∈ Choice.support ω then 0 else ∑ i,(productionData H).GB.κu L b i

/-- A nonempty choice of exterior Gram increments in the independent-half energy. -/
noncomputable def exteriorVarianceCredit (L : ℕ) (B : Finset ℤ) (ω : Choice ((productionData H).CL.T L)) :=
  open Classical in ∑ f ∈ univ.erase (fun _ : ScaleAtom L => false),
    supportEnergy (nativeIndependentFamily U H L ω) (exteriorGramFamily U H L ω) (Fₗ L B) f

theorem nativeIndependentFamily_positive (L : ℕ) (ω : Choice ((productionData H).CL.T L)) (a : ScaleAtom L) :
    reservedCut.Positive (nativeIndependentFamily U H L ω a) := by
  classical
  by_cases h : a∈Choice.support ω
  · simp only [nativeIndependentFamily,onBlocks,h,ite_true]
    exact positive_indepLaw reservedCut (envM_nonneg L ω a)
  · simp only [nativeIndependentFamily,onBlocks,h,ite_false]
    exact (productionData H).law_positive reservedCut_isFamilyCut L a

theorem exteriorVarianceTerm_nonneg (L : ℕ) (B : Finset ℤ) (ω : Choice ((productionData H).CL.T L)) (f : ScaleAtom L → Bool) :
    0 ≤ supportEnergy (nativeIndependentFamily U H L ω) (exteriorGramFamily U H L ω) (Fₗ L B) f := by
  classical
  apply energy_nonneg_of_positive reservedCut
  intro b
  cases f b <;> simp only [Bool.false_eq_true,ite_false,ite_true]
  · exact nativeIndependentFamily_positive U H L ω b
  · by_cases hb : b ∈ Choice.support ω
    · simpa only [exteriorGramFamily,hb,ite_true] using (Variance.positive_zero reservedCut)
    · simpa only [exteriorGramFamily,hb,ite_false] using positive_sum_κu (D:=productionData H) L b

theorem exteriorVarianceCredit_nonneg (L : ℕ) (B : Finset ℤ) (ω : Choice ((productionData H).CL.T L)) :
    0 ≤ exteriorVarianceCredit U H L B ω :=
  sum_nonneg fun f _ => exteriorVarianceTerm_nonneg U H L B ω f

/-- The positive independent-half energy contains the entire nonempty exterior
sum in addition to the reference term. -/
theorem varJ0_reference_add_exterior (L : ℕ) (B : Finset ℤ) (ω : Choice ((productionData H).CL.T L)) :
    varJ0 (productionData H) L B ω (envM (productionData H) L ω) =
      diagonalIntegral (tensorLaw (nativeIndependentFamily U H L ω)) (Fₗ L B)+
        exteriorVarianceCredit U H L B ω := by
  classical
  let D := productionData H
  let J := nativeIndependentFamily U H L ω
  let Q := exteriorGramFamily U H L ω
  let f₀ := fun _ : ScaleAtom L => false
  let T := supportEnergy J Q (Fₗ L B)
  have families : (fun b => if b ∈ Choice.support ω then indepLaw reservedCut (envM D L ω b)
      else D.R.law paperTail L b+∑ i,D.GB.κu L b i) = (fun b => J b+Q b) := by
    funext b
    by_cases hb : b ∈ Choice.support ω <;>
      simp only [J,Q,D,nativeIndependentFamily,exteriorGramFamily,onBlocks,hb,ite_true,ite_false,add_zero]
  have h₀ : T f₀=diagonalIntegral (tensorLaw J) (Fₗ L B) := by simp [T,f₀,supportEnergy]
  rw [←varJ0_eq_muR,families,energy_add_eq_sum]
  change ∑ f,T f = _
  rw [←add_sum_erase _ T (mem_univ f₀),h₀]
  rfl

private theorem native_spectral_properties {L : ℕ} {ω : Choice ((productionData H).CL.T L)}
    (hsel : IsSelection ω) (hw : NativeVarianceWord (hMR:=hMR) (hFour:=hFour) U L ω) :
    let k := wordSpectralCap U H L ω
    0 ≤ k ∧ k ≤ 1/2000 ∧ ∀ b∈Choice.support ω,nativeWordCap U H L ω b ≤ k := by
  classical
  have hs := (support_nonempty_iff ω).mpr hsel.1
  rw [wordSpectralCap,dite_eq_left hs]
  exact ⟨le_max_left ..,max_le (by norm_num) (sup'_le _ _ fun b _ => nativeWordCap_le U H hw b),
    fun b hb => (le_sup' _ hb).trans (le_max_right ..)⟩

/-- Product spectral interpolation at the actual emitted native records,
before any exterior Gram increment is used. -/
theorem actual_native_reference_interpolation (L : ℕ) (B : Finset ℤ) (ω : Choice ((productionData H).CL.T L))
    (hsel : IsSelection ω) (hw : NativeVarianceWord (hMR:=hMR) (hFour:=hFour) U L ω) :
    let k := wordSpectralCap U H L ω
    nativeOldEnergy U H L B (Choice.support ω) ω ≤
      (1-k)*diagonalIntegral (tensorLaw (nativeIndependentFamily U H L ω)) (Fₗ L B)+
      k*diagonalIntegral (tensorLaw (nativeReferenceDiagonal U H L ω)) (Fₗ L B) := by
  classical
  let D := productionData H
  let X := Choice.support ω
  let w := nativeOldWeight U H L ω
  let m := envM D L ω
  let κ := nativeWordCap U H L ω
  have keys (b) (hb : b ∈ X) :
      (∀ z,0 ≤ w b z) ∧ plusMarginal reservedCut (w b) = m b ∧ minusMarginal reservedCut (w b) = m b ∧
      (∀ F G,reservedCut.form (signedIntegral (w b)) F G = reservedCut.form (signedIntegral (w b)) G F) ∧
      CentredNormLe reservedCut (signedIntegral (w b)) (m b) (κ b) := by
    obtain ⟨t,e,ht⟩ := exists_of_mem_support (D:=D) ω hb
    apply recordLaw_inputs (D:=D) ω ht
    simp only [w,κ,nativeOldWeight,nativeWordCap,ht,Option.elim_some]
    exact (nativeVariancePool (hMR:=hMR) (hFour:=hFour) U L b).record t (hw b t e ht)
  have h := energy_le_product_records reservedCut (D.R.law paperTail L) X
    (fun b _ => D.law_positive reservedCut_isFamilyCut L b) (Fₗ L B) w m
    (fun b hb => (keys b hb).1) (fun b hb => (keys b hb).2.1) (fun b hb => (keys b hb).2.2.1)
    (fun b hb => (keys b hb).2.2.2.1) (fun b hb => by rw [show ∑ x,m b x=1 from sum_envM (D:=D) hb];exact one_pos)
    κ (fun b hb => (keys b hb).2.2.2.2) (native_spectral_properties U H hsel hw).2.2
  have he : recFam reservedCut (D.R.law paperTail L) X ∅ w m=nativeIndependentFamily U H L ω := by
    funext b
    simp only [recFam,notMem_empty,ite_false,nativeIndependentFamily,onBlocks]
    rfl
  rw [he] at h
  exact h

private theorem credit_algebra {o J v k x cx γ p ε : ℝ} (hp : p=γ*cx) (hk : 0 ≤ k) (hk1 : k<1)
    (hg : 0 ≤ γ) (ho : o ≤ (1-k)*J+k*v) (hv : v ≤ x*cx+ε) :
    (γ*o-k*x*p)/(1-k) ≤ γ*J+(γ/(1-k)*k)*ε := by
  apply (div_le_iff₀ (sub_pos.mpr hk1)).mpr
  rw [hp]
  have ht : (γ*J+(γ/(1-k)*k)*ε)*(1-k)=γ*((1-k)*J)+γ*k*ε := by
    field_simp [sub_ne_zero.mpr hk1.ne']
  rw [ht]
  have hb := mul_le_mul_of_nonneg_left (ho.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hv hk))) hg
  linarith only [hb]

/-- The restored old-law credit and every nonempty positive exterior term
are simultaneously available from the same independent-half integral. -/
theorem physical_old_and_exterior_credit :
    ∃ c : ℝ,0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y (fun L B =>
      ∀ ω : Choice ((productionData H).CL.T L),IsSelection ω →
      NativeVarianceWord (hMR:=hMR) (hFour:=hFour) U L ω →
      let D := productionData H
      let γ := monomial (D.CL.πt L) ω
      oldVarianceCredit U H L B ω + γ*exteriorVarianceCredit U H L B ω ≤
        γ*varJ0 D L B ω (envM D L ω)+remainder c L B) := by
  classical
  obtain ⟨c,hc,ht⟩ := nativeReferenceDiagonal_bound U H
  let D := productionData H
  let cap := 2*(Real.exp D.CL.S*Real.cosh D.CL.A)
  have hcap : 0 ≤ cap := mul_nonneg (by norm_num) (mul_nonneg (Real.exp_nonneg _) (Real.cosh_pos _).le)
  refine ⟨cap*c,mul_nonneg hcap hc,?_⟩
  filter_upwards [ht,eventually_ge_atTop 1] with L hL Lpos
  intro C hC hi B hB hY ω hsel hw D₀ raw
  let k := wordSpectralCap U H L ω
  let x := (1+scaleU blockScale M₀ Qc stageTau L)*D.Y L B
  let δ := c*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B
  have hv := hL C hC hi B hB hY ω hsel hw
  have hE : diagonalIntegral (tensorLaw (nativeReferenceDiagonal U H L ω)) (Fₗ L B) ≤ x*selProd D L ω+δ := by
    dsimp only [x,selProd,δ]
    convert hv using 1
    ring
  obtain ⟨hk,hkcap,_⟩ := native_spectral_properties U H hsel hw
  obtain ⟨hk1,hn,hcγ⟩ := word_credit_coefficient_bounds U H L ω hw hsel
  have hγ : 0 ≤ raw := monomial_πt_nonneg (D:=D) L ω
  have hreal := credit_algebra (monomial_π_eq (D:=D) L ω) hk hk1 hγ (actual_native_reference_interpolation U H L B ω hsel hw) hE
  have hd : 0 ≤ δ := mul_nonneg (mul_nonneg hc (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (density_nonneg _ _)
  have hr : raw/(1-k)*k ≤ cap := (mul_le_of_le_one_right hn hk1.le).trans hcγ
  have ha : (L:ℝ)^(-(1/250:ℝ)) ≤ (L:ℝ)^(-cancellationDecay) := Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast Lpos) (by norm_num [cancellationDecay])
  have he : (raw/(1-k)*k)*δ ≤ remainder (cap*c) L B := by
    calc _ ≤ cap*δ := mul_le_mul_of_nonneg_right hr hd
         _ = (cap*c)*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B := by dsimp only [δ];ring
         _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (mul_nonneg hcap hc)) (density_nonneg _ _)
  have hh : oldVarianceCredit U H L B ω ≤ raw*diagonalIntegral (tensorLaw (nativeIndependentFamily U H L ω)) (Fₗ L B)+
      remainder (cap*c) L B := hreal.trans (add_le_add le_rfl he)
  rw [varJ0_reference_add_exterior U H,mul_add]
  linarith only [hh]

end Sarkozy.RecordInduction.Selected.Repair
