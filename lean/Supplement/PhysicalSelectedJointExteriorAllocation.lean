module

public import Supplement.PhysicalSelectedJointExteriorWordPrice
public import Supplement.PhysicalSelectedJointExteriorClass
public import Supplement.PhysicalSelectedJointAllowanceClosing

/-! The physical allocation after restoration of the distinct singly exterior
matching backgrounds of symmetric matching singletons. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair

open Filter Finset Function Sarkozy.TheoremC Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor
  Sarkozy.MainAnchor Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.PartV Sarkozy.PaperFrame Sarkozy.DensityFibre
  Sarkozy.BlockSpecPaper Sarkozy.RecordInduction.BlockClosing Sarkozy.FourierArithmetic Sarkozy.Structured
  Sarkozy.Comparison Sarkozy.RecordExpansion Sarkozy.RecordExpansion.Choice Sarkozy.OpsVariance Sarkozy.Variance
  Sarkozy.Functional Sarkozy.DensityChain2 Sarkozy.DensityChain Sarkozy.IndexSupport Sarkozy.FirstStagePaper
  Sarkozy.MiddleRecords Sarkozy.EnvelopeInputs Sarkozy.EnvelopeEnergiesPaper Sarkozy.DensityUpgrade
  Sarkozy.TheoremCBlock Sarkozy.PartVRecords Sarkozy.EnvelopeSteps Sarkozy.ClassInputsPaper ChosenMiddle
open scoped Topology

set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 1024
set_option maxRecDepth 8192
set_option linter.constructorNameAsVariable false

attribute [local irreducible] matchingWords matchingParityGroup matchingKeys

local notation "blocks" => paperAtomMap blockMap
local notation "Fₗ" => blockLift paperM0 blocks paperTail
local notation "M₀" => modulus paperPr paperH
local notation "Qc" => cliqueConstant paperM0 paperEP

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A) {G : Refinement (U.toPrefix (hMR := hMR) (hFour := hFour) prices).toFamily}
  {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (I := (U.toPrefix (hMR := hMR) (hFour := hFour) prices).toFamily)
    (prefixOnly (I := U.toPrefix (hMR := hMR) (hFour := hFour) prices) G) d)

/-- At a singleton the class spends the full opposite-orientation exterior
sum at the smaller of its two raw weights. Larger classes keep their paired price. -/
noncomputable def singletonExteriorGroupPrice (L : ℕ) (B : Finset ℤ) (k : MatchingParityKey L) :=
  if k.1.card=1 then
    matchingClassExteriorPrice (matchingParityGroup U H L k) (matchingWordLeft U H L)
      (wordCreditWeight U H L) (rawWordPrice U H L) (wordBasePrice U H L B) (wordCreditDebt U H L B)
      (oldFreeEntry U H L B) (matchingPairCarry U H L B k.1) (productOrbitMain U H L B k.1)
      (singletonExteriorCarry U H L B k.1)
  else parityGroupPrice U H L B k

noncomputable def singletonExteriorLoss (L : ℕ) (B : Finset ℤ) :=
  open Classical in
  (∑ ω∈(univ.filter IsSelection)\(matchingWords U H L),oldFreeEntry U H L B ω)+
    ∑ k∈matchingKeys U H L,singletonExteriorGroupPrice U H L B k

private theorem physical_singleton_groups (ao : Target.AhlgrenOno) (roots : TiltedPrimeRows) :
    ∃ c : ℝ,0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y (fun L B =>
      ∀ k∈matchingKeys U H L,
        (∑ ω∈matchingParityGroup U H L k,varianceEntry U H L B ω (singletonExteriorWordEstimate U H L B ω)) ≤
          singletonExteriorGroupPrice U H L B k+
          ((matchingParityGroup U H L k).card:ℝ)*(c*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B)) := by
  classical
  obtain ⟨a,ha,ht⟩ := physical_product_matching_restoration U H ao roots
  obtain ⟨b,hb,hu⟩ := physical_aligned_matching_abs U H
  obtain ⟨v,hv,hw⟩ := physical_singleton_exterior_carry U H ao roots
  obtain ⟨old,hold,hp⟩ := physical_matching_parity_groups U H ao roots
  let D := productionData H
  let cap := 2*(Real.exp D.CL.S*Real.cosh D.CL.A)
  let d := pairedErrorCap hW
  let r := max a b
  let c := cap*((d+1)*r+v)
  have hcap : 0 ≤ cap := mul_nonneg (by norm_num) (mul_nonneg (Real.exp_nonneg _) (Real.cosh_pos _).le)
  have hd := pairedErrorCap_nonneg hW
  have hr : 0 ≤ r := ha.trans (le_max_left ..)
  have hc : 0 ≤ c := mul_nonneg hcap (add_nonneg (mul_nonneg (add_nonneg hd zero_le_one) hr) hv)
  refine ⟨max c old,hc.trans (le_max_left ..),?_⟩
  filter_upwards [ht,hu,hw,hp] with L hL uL wL pL
  intro C hC hi B hB hY k hk
  let W := matchingParityGroup U H L k
  let X := k.1
  let er (t : ℝ) := t*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B
  have he (t : ℝ) (h : 0 ≤ t) : 0 ≤ er t := mul_nonneg (mul_nonneg h (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (density_nonneg _ _)
  have em {t s : ℝ} (h : t ≤ s) : er t ≤ er s := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (density_nonneg _ _)
  by_cases hs : X.card=1
  · have hgroup (ω : Choice (D.CL.T L)) (h : ω∈W) : ω∈matchingWords U H L ∧ Choice.support ω=X := by
      unfold W matchingParityGroup at h
      rw [Finset.mem_filter] at h
      exact ⟨h.1,congrArg (fun q : MatchingParityKey L => q.1) h.2⟩
    have hx : X.Nonempty := card_pos.mp (by rw [hs];decide)
    have hm : MiddleSupport X := by
      unfold matchingKeys at hk
      obtain ⟨ω,hω,eq⟩ := mem_image.mp hk
      have hsec := (mem_matchingWords U H (L:=L) (ω:=ω) hω).2.1
      have hX : Choice.support ω=X := congrArg (fun q : MatchingParityKey L => q.1) eq
      exact hX ▸ native_middle_support U H L ω hsec
    let Y := alignedMatchingEnergy U H L B X
    let Z := orientedExteriorSum U H L B X
    let P := matchingPairCarry U H L B X
    let A := productOrbitMain U H L B X
    let E := singletonExteriorCarry U H L B X
    let f := fun ω => varianceEntry U H L B ω (singletonExteriorWordEstimate U H L B ω)
    have hpa := hL C hC hi B hB hY X hx hm
    have hP : P ≤ Y 0+Y 1+d*er r := hpa.trans (add_le_add le_rfl ((mul_le_mul_of_nonneg_right
      (paired_error_le hW L X) (he a ha)).trans (mul_le_mul_of_nonneg_left (em (le_max_left a b)) hd)))
    have hA (j : Fin 2) : |Y j| ≤ A+er r :=
      (uL C hC hi B hB hY X hx hm j).trans (add_le_add le_rfl (em (le_max_right a b)))
    have hE : E ≤ Z 0+Z 1+er v := wL C hC hi B hB hY X hx hm
    have hword (t : Choice (D.CL.T L)) (hh : t∈W) : f t ≤ wordBasePrice U H L B t ∧
        f t ≤ wordBasePrice U H L B t+wordCreditDebt U H L B t-
          wordCreditWeight U H L t*(if matchingWordLeft U H L t then Y 0 else Y 1)-
          rawWordPrice U H L t*(if matchingWordLeft U H L t then Z 0 else Z 1) := by
      obtain ⟨hw,heq⟩ := hgroup t hh
      have h := singletonExteriorEntry_bounds U H L B t hw (heq ▸ hs)
      dsimp only at h
      rw [heq] at h
      exact h
    have hz := matchingClassExterior_bound W (matchingWordLeft U H L) (wordCreditWeight U H L) (rawWordPrice U H L)
      (wordBasePrice U H L B) (wordCreditDebt U H L B) (oldFreeEntry U H L B) f (Y 0) (Y 1) P A (er r) d cap (Z 0) (Z 1) E (er v)
      (he r hr) hd hcap (hA 0) (hA 1) hP (orientedExteriorSum_nonneg U H L B X hm 0)
      (orientedExteriorSum_nonneg U H L B X hm 1) (he v hv) hE
      (fun t hh => by
        have h := mem_matchingWords U H (L:=L) (ω:=t) (hgroup t hh).1
        exact (word_credit_coefficient_bounds U H L t h.2.1 h.1).2)
      (fun t hh => by
        have h := mem_matchingWords U H (L:=L) (ω:=t) (hgroup t hh).1
        exact rawWordPrice_bounds U H L t h.1 h.2.1)
      (fun t _ => singletonExteriorEntry_le_free U H L B t) (fun t hh => (hword t hh).1) (fun t hh => (hword t hh).2)
    rw [singletonExteriorGroupPrice,ite_eq_left hs]
    apply hz.trans
    apply add_le_add le_rfl
    have e1 : (W.card:ℝ)*cap*((d+1)*er r+er v)=(W.card:ℝ)*er c := by dsimp only [er,c];ring
    exact e1.le.trans (mul_le_mul_of_nonneg_left (em (le_max_left c old)) (Nat.cast_nonneg _))
  · rw [singletonExteriorGroupPrice,ite_eq_right hs]
    have hp := pL C hC hi B hB hY k hk
    have hle := sum_le_sum (s:=W) (fun ω _ => varianceEntry_mono U H L B ω (singletonExteriorWordEstimate_le_fold U H L B ω))
    exact hle.trans (hp.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (em (le_max_right c old)) (Nat.cast_nonneg _))))

/-- The positive variance loss is bounded at the explicitly restored class
prices, including just the distinct one-site exterior insertions. -/
theorem positiveVarianceLoss_le_singletonExterior (ao : Target.AhlgrenOno) (roots : TiltedPrimeRows) :
    ∃ c : ℝ,0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y (fun L B =>
      positiveVarianceLoss U H L B ≤ singletonExteriorLoss U H L B+remainder c L B) := by
  classical
  obtain ⟨c,hc,ht⟩ := physical_singleton_groups U H ao roots
  obtain ⟨cw,hcw,hu⟩ := positiveVarianceLoss_le_singletonExteriorWords U H ao roots
  let n := prefixChoiceCount (hMR:=hMR) (hFour:=hFour) U
  refine ⟨cw+(n:ℝ)*c,add_nonneg hcw (mul_nonneg (Nat.cast_nonneg _) hc),?_⟩
  filter_upwards [ht,hu,eventually_ge_atTop 1] with L hL uL hpos
  intro C hC hi B hB hY
  let S := univ.filter fun ω : Choice ((productionData H).CL.T L) => IsSelection ω
  let W := matchingWords U H L
  let G := matchingParityGroup U H L
  let f := fun ω => varianceEntry U H L B ω (singletonExteriorWordEstimate U H L B ω)
  let δ := c*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B
  have he : 0 ≤ δ := mul_nonneg (mul_nonneg hc (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (density_nonneg _ _)
  have hsub : W⊆S := by unfold W matchingWords S;exact filter_subset _ _
  have hcard : W.card≤n := native_word_count U H L W fun t hh => (mem_matchingWords U H (L:=L) (ω:=t) hh).2.1
  have hg := hL C hC hi B hB hY
  unfold matchingKeys matchingParityGroup at hg
  let g := singletonExteriorGroupPrice U H L B
  have hsum : (∑ ω∈S,f ω) ≤ singletonExteriorLoss U H L B+(n:ℝ)*δ := by
    unfold singletonExteriorLoss matchingKeys
    exact sum_parity_groups S W (matchingParityKey U H L) f (oldFreeEntry U H L B) g n he hsub hcard
      (fun ω _ => singletonExteriorEntry_le_free U H L B ω) hg
  have hp : (L:ℝ)^(-(1/250:ℝ)) ≤ (L:ℝ)^(-cancellationDecay) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hpos) (by norm_num [cancellationDecay])
  have herror : (n:ℝ)*δ ≤ remainder ((n:ℝ)*c) L B := by
    calc _ = ((n:ℝ)*c)*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B := by dsimp only [δ];ring
         _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (mul_nonneg (Nat.cast_nonneg _) hc)) (density_nonneg _ _)
  have hw : positiveVarianceLoss U H L B ≤ (∑ ω∈S,f ω)+remainder cw L B := uL C hC hi B hB hY
  rw [JointClosing.remainder_add]
  linarith only [hsum,hw,herror]

section Final

variable (g : FoldGrams hW A)
local notation "Native" => signedMiddleRefinements (hMR := hMR) (hFour := hFour) U (sideInputs hW A g)
variable (K : ComplementBounds (prefixOnly (blockRefinement (refinementOfMiddle
  (U.toPrefix (hMR := hMR) (hFour := hFour) prices)
  (signedMiddleRefinements (hMR := hMR) (hFour := hFour) U (sideInputs hW A g))))) d)

/-- The selected twelve-query allocation with disjoint singly exterior matching
restoration and the exact or selected seven-row spectral matching mean. -/
def SingletonExteriorBlockBound (spectral : Bool) (h : ℝ) : Prop :=
  let P := transferSingletonBounds U g (blockRefinement_middle Native) K
  VarianceAllocationWithLoss U P (singletonExteriorLoss U P)
    (if spectral then spectralMatchingCredit U g P else matchingMeanCredit U g P) h

theorem positiveVarianceBlockBound_of_singletonExterior (ao : Target.AhlgrenOno) (roots : TiltedPrimeRows)
    {spectral : Bool} {h : ℝ} (hb : SingletonExteriorBlockBound U g K spectral h) : PositiveVarianceBlockBound U g K h := by
  let P := transferSingletonBounds U g (blockRefinement_middle Native) K
  obtain ⟨u,hu,c,hc,ht⟩ := hb
  obtain ⟨v,hv,hs⟩ := positiveVarianceLoss_le_singletonExterior U P ao roots
  refine ⟨u,hu,c+63*v,add_nonneg hc (mul_nonneg (by norm_num) hv),?_⟩
  filter_upwards [ht,hs] with L hL sL
  intro C hC hi B hB hY
  let A₀ := matchingMeanCredit U g P
  let A₁ := if spectral then spectralMatchingCredit U g P else A₀
  have hmean (s : Bool) : A₁ s L B ≤ A₀ s L B := by
    cases hspec : spectral
    · simp only [A₁,hspec,Bool.false_eq_true,ite_false,le_rfl]
    · simpa only [A₁,hspec,ite_true,A₀] using spectralMatchingCredit_le U g P roots s L B
  have h₁ := hL C hC hi B hB hY
  have h₂ := sL C hC hi B hB hY
  have he : remainder c L B+63*remainder v L B=remainder (c+63*v) L B := by unfold remainder;ring
  rw [←he]
  change 63*positiveVarianceLoss U P L B-(A₀ true L B+A₀ false L B)/2+
    _ ≤ _
  change 63*singletonExteriorLoss U P L B-(A₁ true L B+A₁ false L B)/2+
    _ ≤ _ at h₁
  linarith only [h₁,h₂,hmean true,hmean false]

end Final
end Sarkozy.RecordInduction.Selected.Repair
