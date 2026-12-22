module

public import Supplement.PhysicalSelectedJointMatchingWords

/-! The physical allocation with all old variance energies removed. Matched
orientations are priced jointly on their native support and parity. Other
selected words retain their signed alternatives, homogeneous fold price,
and default diagonal upper bound. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair

open Filter Finset Function Sarkozy.TheoremC Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor
  Sarkozy.MainAnchor Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.PartV Sarkozy.PaperFrame Sarkozy.DensityFibre
  Sarkozy.BlockSpecPaper Sarkozy.RecordInduction.BlockClosing Sarkozy.RecordInduction.Production
  Sarkozy.FourierArithmetic Sarkozy.Structured Sarkozy.Comparison Sarkozy.RecordExpansion Sarkozy.RecordExpansion.Choice
  Sarkozy.OpsVariance Sarkozy.Variance Sarkozy.Functional Sarkozy.DensityChain2 Sarkozy.DensityChain Sarkozy.IndexSupport
  Sarkozy.FirstStagePaper Sarkozy.MiddleRecords Sarkozy.EnvelopeInputs Sarkozy.EnvelopeEnergiesPaper Sarkozy.DensityUpgrade
  Sarkozy.TheoremCBlock Sarkozy.PartVRecords Sarkozy.EnvelopeSteps Sarkozy.ClassInputsPaper ChosenMiddle
open scoped Topology

set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 1024
set_option maxRecDepth 8192
set_option linter.constructorNameAsVariable false

attribute [local irreducible] matchingWords matchingParityGroup matchingKeys

namespace ChosenMiddle

noncomputable def mergeCap := ∏ a : PaperAtom Blk,(1+middleProductEpsilon 0 (.inl a))

private theorem mergeCap_pos : 0 < mergeCap :=
  prod_pos (fun a _ => by linarith only [middleProductEpsilon_nonneg 0 (.inl a)])

private theorem mergeMass_le_cap (L : ℕ) (E : Finset (ScaleAtom L)) : productMergeMass L E ≤ mergeCap := by
  classical
  have eq : (∏ a : ScaleAtom L,(1+middleProductEpsilon L a))=mergeCap := by
    change (∏ a : (PaperAtom Blk) ⊕ (PaperJt L),(1+middleProductEpsilon L a))=_
    rw [Fintype.prod_sum_type]
    have ht : (∏ a : PaperJt L,(1+middleProductEpsilon L (.inr a)))=1 :=
      prod_eq_one (fun _ _ => by change (1:ℝ)+0=1;ring)
    rw [ht,mul_one]
    unfold mergeCap
    apply prod_congr rfl
    rintro (q|b) _ <;> rfl
  have h := prod_le_prod_of_subset_of_one_le₀ (f:=fun a => 1+middleProductEpsilon L a) (subset_univ E)
    (fun a _ => add_nonneg zero_le_one (middleProductEpsilon_nonneg ..)) (fun a _ _ => le_add_of_nonneg_right (middleProductEpsilon_nonneg ..))
  rw [eq] at h
  unfold productMergeMass
  linarith

noncomputable def pairedErrorCap (w : Target.Weil) := 4*rootMassCap w+2*mergeCap

theorem pairedErrorCap_nonneg (w : Target.Weil) : 0≤pairedErrorCap w :=
  add_nonneg (mul_nonneg (by norm_num) (rootMassCap_pos w).le) (mul_nonneg (by norm_num) mergeCap_pos.le)

theorem paired_error_le (w : Target.Weil) (L : ℕ) (E : Finset (ScaleAtom L)) :
    2*(2*productExcessMass w L E+1)+2*productMergeMass L E ≤ pairedErrorCap w := by
  unfold pairedErrorCap
  linarith only [productExcessMass_le_cap w L E,mergeMass_le_cap L E]

end ChosenMiddle

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A) {G : Refinement (U.toPrefix (hMR := hMR) (hFour := hFour) prices).toFamily}
  {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (I := (U.toPrefix (hMR := hMR) (hFour := hFour) prices).toFamily)
    (prefixOnly (I := U.toPrefix (hMR := hMR) (hFour := hFour) prices) G) d)

private noncomputable def entered (L : ℕ) (B : Finset ℤ) (ω : Choice ((productionData H).CL.T L)) :=
  varianceEntry U H L B ω (foldProductWordEstimate U H L B ω)

private theorem entry_le_free (L : ℕ) (B : Finset ℤ) (ω : Choice ((productionData H).CL.T L)) :
    entered U H L B ω ≤ oldFreeEntry U H L B ω :=
  varianceEntry_mono U H L B ω (foldProductWordEstimate_le_free U H L B ω)

private theorem entry_le_priced (L : ℕ) (B : Finset ℤ) (ω : Choice ((productionData H).CL.T L))
    (h : ω∈matchingWords U H L) : entered U H L B ω ≤ pricedVarianceWord U H L B ω := by
  unfold matchingWords at h
  simp only [mem_filter,mem_univ,true_and] at h
  unfold entered foldProductWordEstimate
  rw [ite_eq_right h.2.2.1]
  exact varianceEntry_le U H L B ω h.2.1 _

/-- Uniform accounting for one physically realized support/parity class.
The common error is multiplied only by the number of words in that class. -/
theorem physical_matching_parity_groups (ao : Target.AhlgrenOno) (roots : TiltedPrimeRows) :
    ∃ c : ℝ,0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y (fun L B =>
      ∀ k∈matchingKeys U H L,
        (∑ ω∈matchingParityGroup U H L k,varianceEntry U H L B ω (foldProductWordEstimate U H L B ω)) ≤ parityGroupPrice U H L B k+
          ((matchingParityGroup U H L k).card:ℝ)*(c*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B)) := by
  classical
  obtain ⟨a,ha,ht⟩ := physical_product_matching_restoration U H ao roots
  obtain ⟨b,hb,hu⟩ := physical_aligned_matching_abs U H
  let D := productionData H
  let cap := 2*(Real.exp D.CL.S*Real.cosh D.CL.A)
  let d := pairedErrorCap hW
  let r := max a b
  let c := cap*(d+1)*r
  have hcap : 0≤cap := mul_nonneg (by norm_num) (mul_nonneg (Real.exp_nonneg _) (Real.cosh_pos _).le)
  have hd := pairedErrorCap_nonneg hW
  have hr : 0≤r := ha.trans (le_max_left ..)
  refine ⟨c,mul_nonneg (mul_nonneg hcap (add_nonneg hd zero_le_one)) hr,?_⟩
  filter_upwards [ht,hu] with L hL uL
  intro C hC hi B hB hY k hk
  let W := matchingParityGroup U H L k
  let E := k.1
  let er (t : ℝ) := t*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B
  have he (t : ℝ) (h : 0≤t) : 0≤er t := mul_nonneg (mul_nonneg h (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (density_nonneg _ _)
  have em {t s : ℝ} (h : t ≤ s) : er t ≤ er s := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (density_nonneg _ _)
  have wmem (ω : Choice (D.CL.T L)) (h : ω∈W) : ω∈matchingWords U H L ∧ Choice.support ω=E := by
    unfold W matchingParityGroup at h
    rw [Finset.mem_filter] at h
    obtain ⟨ht,hk⟩ := h
    constructor
    · exact ht
    · exact congrArg (fun q : MatchingParityKey L => q.1) hk
  unfold matchingKeys at hk
  simp only [mem_image] at hk
  obtain ⟨ω,hw,hkey⟩ := hk
  have hs : Choice.support ω=E := congrArg Prod.fst hkey
  unfold matchingWords at hw
  simp only [mem_filter,mem_univ,true_and] at hw
  have hE : E.Nonempty := hs ▸ (support_nonempty_iff ω).mpr hw.1.1
  have hm : MiddleSupport E := hs ▸ native_middle_support U H L ω hw.2.1
  let Y (j : Fin 2) := alignedMatchingEnergy U H L B E j
  let P := matchingPairCarry U H L B E
  let A := productOrbitMain U H L B E
  have hpa := hL C hC hi B hB hY E hE hm
  have hP : P≤Y 0+Y 1+d*er r := hpa.trans (add_le_add le_rfl ((mul_le_mul_of_nonneg_right (paired_error_le hW L E) (he a ha)).trans
    (mul_le_mul_of_nonneg_left (em (le_max_left a b)) hd)))
  have hA (j : Fin 2) : |Y j|≤A+er r :=
    (uL C hC hi B hB hY E hE hm j).trans (add_le_add le_rfl (em (le_max_right a b)))
  have hcred (t : Choice (D.CL.T L)) (hh : t∈W) : entered U H L B t≤wordBasePrice U H L B t+wordCreditDebt U H L B t-
      wordCreditWeight U H L t*(if matchingWordLeft U H L t then Y 0 else Y 1) := by
    obtain ⟨hm,hs⟩ := wmem t hh
    have h := entry_le_priced U H L B t hm
    rw [pricedVarianceWord_eq_class,matchingWord_old U H L B t hm,hs] at h
    exact h.trans (by linarith only [le_max_right 0 (wordCreditWeight U H L t*(if matchingWordLeft U H L t then Y 0 else Y 1)-wordCreditDebt U H L B t)])
  have z := matchingClassPrice_bound W (matchingWordLeft U H L) (wordCreditWeight U H L)
    (wordBasePrice U H L B) (wordCreditDebt U H L B) (oldFreeEntry U H L B) (entered U H L B)
    (Y 0) (Y 1) P A (er r) d cap (he r hr) hd hcap (hA 0) (hA 1) hP
    (fun t h => by
      have ht := (wmem t h).1
      unfold matchingWords at ht
      simp only [mem_filter,mem_univ,true_and] at ht
      exact (word_credit_coefficient_bounds U H L t ht.2.1 ht.1).2)
    (fun t _ => entry_le_free U H L B t)
    (fun t h => (entry_le_priced U H L B t (wmem t h).1).trans (pricedVarianceWord_le_base U H L B t)) hcred
  apply z.trans_eq
  change parityGroupPrice U H L B k+(W.card:ℝ)*cap*(d+1)*er r=_
  dsimp only [er,c,W]
  ring

/-- Total variance price after the two matching orientations have been
grouped at fixed support and parity. No pre-replacement energy remains. -/
noncomputable def parityVarianceLoss (L : ℕ) (B : Finset ℤ) :=
  open Classical in
  (∑ ω∈(univ.filter IsSelection)\(matchingWords U H L),oldFreeEntry U H L B ω)+
    ∑ k∈matchingKeys U H L,parityGroupPrice U H L B k

/-- Sum disjoint finite parity classes with a uniform error per actual word. -/
theorem sum_parity_groups {T K : Type} [DecidableEq T] [DecidableEq K] (S W : Finset T)
    (key : T → K) (f guard : T → ℝ) (g : K → ℝ) (n : ℕ) {δ : ℝ} (he : 0≤δ)
    (hsub : W⊆S) (hcard : W.card≤n) (h₁ : ∀ t∈S\W,f t≤guard t)
    (h₂ : ∀ k∈W.image key,(∑ t∈W.filter (fun t => key t=k),f t)≤g k+((W.filter (fun t => key t=k)).card:ℝ)*δ) :
    (∑ t∈S,f t)≤(∑ t∈S\W,guard t)+(∑ k∈W.image key,g k)+(n:ℝ)*δ := by
  have hf := sum_fiberwise_of_maps_to (s:=W) (t:=W.image key) (g:=key) (fun _ h => mem_image_of_mem _ h) f
  have hn : (∑ k∈W.image key,((W.filter (fun t => key t=k)).card:ℝ))=W.card := by
    exact_mod_cast (card_eq_sum_card_image key W).symm
  have hsum := sum_le_sum h₂
  rw [hf,sum_add_distrib,←sum_mul,hn] at hsum
  have houtside := sum_le_sum h₁
  have herr := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard : (W.card:ℝ)≤n) he
  rw [←sum_sdiff hsub]
  linarith only [hsum,houtside,herr]

/-- Replacing matching words classwise and spending the full diagonal
on the remaining unaligned words costs a uniform density-linear error. -/
theorem estimated_loss_le_parity (ao : Target.AhlgrenOno) (roots : TiltedPrimeRows) :
    ∃ c : ℝ,0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y (fun L B =>
      estimatedVarianceLoss U H L B (foldProductWordEstimate U H L B) ≤ parityVarianceLoss U H L B+remainder c L B) := by
  classical
  obtain ⟨c,hc,ht⟩ := physical_matching_parity_groups U H ao roots
  let n := prefixChoiceCount (hMR:=hMR) (hFour:=hFour) U
  refine ⟨(n:ℝ)*c,mul_nonneg (Nat.cast_nonneg _) hc,?_⟩
  filter_upwards [ht,eventually_ge_atTop 1] with L hL hpos
  intro C hC hi B hB hY
  let S := univ.filter fun ω : Choice ((productionData H).CL.T L) => IsSelection ω
  let W := matchingWords U H L
  let ks := matchingKeys U H L
  let f := entered U H L B
  let G := matchingParityGroup U H L
  let g := parityGroupPrice U H L B
  let δ := c*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B
  have he : 0≤δ := mul_nonneg (mul_nonneg hc (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (density_nonneg _ _)
  have hsub : W⊆S := by unfold W matchingWords S;exact filter_subset _ _
  have hcard : W.card≤n := by
    apply native_word_count U H L W
    intro t ht
    change t∈matchingWords U H L at ht
    unfold matchingWords at ht
    simp only [mem_filter,mem_univ,true_and] at ht
    exact ht.2.1
  have hg := hL C hC hi B hB hY
  unfold matchingKeys matchingParityGroup at hg
  have hsum : (∑ ω∈S,f ω) ≤ (∑ ω∈S\W,oldFreeEntry U H L B ω)+(∑ k∈ks,g k)+(n:ℝ)*δ := by
    unfold ks matchingKeys
    exact sum_parity_groups S W (matchingParityKey U H L) f (oldFreeEntry U H L B) g n he hsub hcard
      (fun ω _ => entry_le_free U H L B ω) hg
  have hp : (L:ℝ)^(-(1/250:ℝ)) ≤ (L:ℝ)^(-cancellationDecay) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hpos) (by norm_num [cancellationDecay])
  have herror : (n:ℝ)*δ ≤ remainder ((n:ℝ)*c) L B := by
    calc _ = ((n:ℝ)*c)*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B := by dsimp only [δ];ring
         _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (mul_nonneg (Nat.cast_nonneg _) hc)) (density_nonneg _ _)
  exact hsum.trans (add_le_add le_rfl herror)

theorem pricedVarianceLoss_le_parity (ao : Target.AhlgrenOno) (roots : TiltedPrimeRows) :
    ∃ c : ℝ,0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y (fun L B =>
      pricedVarianceLoss U H L B ≤ parityVarianceLoss U H L B+remainder c L B) := by
  obtain ⟨c,hc,hf⟩ := estimated_fold_product_loss U H ao roots
  obtain ⟨v,hv,hm⟩ := estimated_loss_le_parity U H ao roots
  refine ⟨c+v,add_nonneg hc hv,?_⟩
  filter_upwards [hf,hm] with L f m
  intro C hC hi B hB hY
  have he : remainder (c+v) L B=remainder c L B+remainder v L B := by unfold remainder;ring
  rw [he]
  linarith only [f C hC hi B hB hY,m C hC hi B hB hY]

section Final

variable (g : FoldGrams hW A)
local notation "Native" => signedMiddleRefinements (hMR := hMR) (hFour := hFour) U (sideInputs hW A g)
variable (K : ComplementBounds (prefixOnly (blockRefinement (refinementOfMiddle
  (U.toPrefix (hMR := hMR) (hFour := hFour) prices)
  (signedMiddleRefinements (hMR := hMR) (hFour := hFour) U (sideInputs hW A g))))) d)

/-- The allocation on physical support/parity classes, with the exact or
the seven-row spectral matching mean. -/
def PairedProductVarianceBlockBound (spectral : Bool) (h : ℝ) : Prop :=
  let P := transferSingletonBounds U g (blockRefinement_middle Native) K
  VarianceAllocationWithLoss U P (parityVarianceLoss U P)
    (if spectral then spectralMatchingCredit U g P else matchingMeanCredit U g P) h

theorem pricedVarianceBlockBound_of_pairedProducts (ao : Target.AhlgrenOno) (roots : TiltedPrimeRows)
    {spectral : Bool} {h : ℝ} (hb : PairedProductVarianceBlockBound U g K spectral h) : PricedVarianceBlockBound U g K h := by
  let P := transferSingletonBounds U g (blockRefinement_middle Native) K
  have hz := pricedVarianceLoss_le_parity U P ao roots
  cases spectral
  · exact pricedVarianceAllocation_of_loss U P _ _ hb hz
  · exact pricedVarianceBlockBound_of_spectral U g K roots (pricedVarianceAllocation_of_loss U P _ _ hb hz)

end Final
end Sarkozy.RecordInduction.Selected.Repair
