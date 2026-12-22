module

public import Supplement.PhysicalSelectedJointProductRestoration
public import Supplement.PhysicalSelectedJointMatchingEnergy

/-! Paired matching restoration for products of actual middle records. At
the first chamber the two old folds occupy transpose positions in a common
positive block matrix. The entire merge expansion has the ordinary
squared-step price. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle

open Filter Finset Function Sarkozy.TheoremC Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor
  Sarkozy.MainAnchor Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.PartV Sarkozy.PaperFrame Sarkozy.DensityFibre
  Sarkozy.BlockSpecPaper Sarkozy.RecordInduction.BlockClosing Sarkozy.RecordInduction.Production
  Sarkozy.FourierArithmetic Sarkozy.Structured Sarkozy.Comparison Sarkozy.RecordExpansion Sarkozy.OpsVariance
  Sarkozy.Variance Sarkozy.Functional Sarkozy.DensityChain2 Sarkozy.DensityChain Sarkozy.IndexSupport
  Sarkozy.FirstStagePaper Sarkozy.MiddleRecords Sarkozy.Labellings Sarkozy.SignedComponents Sarkozy.MiddleRefinement Sarkozy.SignedDecomp
  Sarkozy.EnvelopeInputs Sarkozy.EnvelopeEnergiesPaper Sarkozy.DensityUpgrade Sarkozy.MiddleComparison
  Sarkozy.TheoremCBlock Sarkozy.PartVRecords Sarkozy.DensityMoments

set_option synthInstance.maxSize 1024
local notation "blocks" => paperAtomMap blockMap
local notation "Fₗ" => blockLift paperM0 blocks paperTail
local notation "M₀" => modulus paperPr paperH
local notation "Qc" => cliqueConstant paperM0 paperEP

noncomputable def middleProductMatching (w : Target.Weil) (L : ℕ) (j : Fin 2) (merge : Bool) :
    (a : ScaleAtom L) → TheoremCBlock.AtomMeasure paperM0 blocks paperTail L a
  | .inl (.inr b) => match blockSite b with
    | .inl i => if merge then oldMerge b i (blockNonempty w b) j else oldMatching b i (blockNonempty w b) j
    | .inr _ => 0
  | .inl (.inl _) | .inr _ => 0

noncomputable def middleProductEpsilon (L : ℕ) : ScaleAtom L → ℝ
  | .inl (.inr b) => match blockSite b with
    | .inl i => matchingEpsilon b i
    | .inr _ => 0
  | .inl (.inl _) | .inr _ => 0

theorem middleProductEpsilon_nonneg (L : ℕ) (a : ScaleAtom L) : 0 ≤ middleProductEpsilon L a := by
  rcases a with (q|b)|j
  · exact le_rfl
  · cases hs : blockSite b with
    | inl i => simpa only [middleProductEpsilon,hs] using epsilon_nonneg b i
    | inr j => simp [middleProductEpsilon,hs]
  · exact le_rfl

/-- The excess mass of all matching products with at least one merge. -/
noncomputable def productMergeMass (L : ℕ) (E : Finset (ScaleAtom L)) :=
  (∏ a∈E,(1+middleProductEpsilon L a))-1

theorem productMergeMass_nonneg (L : ℕ) (E : Finset (ScaleAtom L)) : 0 ≤ productMergeMass L E :=
  sub_nonneg.mpr ((show (1:ℝ)=(∏ _a∈E,(1:ℝ)) by simp).le.trans
    (prod_le_prod₀ (fun _ _ => zero_le_one) (fun a _ => le_add_of_nonneg_right (middleProductEpsilon_nonneg L a))))

private theorem nonroot_unit (w : Target.Weil) {b : Blk} {i : Fin 33} (hs : blockSite b=.inl i)
    (t : PType) (hnt : t ≠ .L) (j : t.Pat) :
    UnitInsertion (signedIntegral (midComponent (jointFrame b i (blockNonempty w b)).F (true,⟨t,j⟩)).weight) := by
  let hn := blockNonempty w b
  let ρ := (root i).law (primes b) hn
  let k : MidIdx := (true,⟨t,j⟩)
  have hk : k≠OpsVariance.rootIdx := fun h => hnt (congrArg (fun v : MidIdx => v.2.1) h)
  have hp (v) : 64≤primes b v := (by decide : 64≤2^24).trans ((table_check i).1.trans (blockPrimes_mem_piece hs v).1)
  exact UnitInsertion.of_law _ (nonroot_uniform (primes b) hn ρ k hk)
    ((nonroot_good_moment (primes b) hp hn ρ k hk rfl).mono_exponent zero_le_one (by norm_num) (by norm_num [params]))

private theorem matching_unit (w : Target.Weil) (L : ℕ) {E : Finset (ScaleAtom L)} (hm : MiddleSupport E)
    (a : ScaleAtom L) (ha : a∈E) (j : Fin 2) (m : Bool) : UnitInsertion (middleProductMatching w L j m a) := by
  obtain ⟨b,i,rfl,hs⟩ := hm a ha
  cases m
  · simpa only [middleProductMatching,hs,Bool.false_eq_true,ite_false] using nonroot_unit w hs .S (by decide) j
  · simpa only [middleProductMatching,hs,ite_true] using nonroot_unit w hs .R (by decide) (j,j.castSucc)

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A) {G : Refinement (U.toPrefix (hMR := hMR) (hFour := hFour) prices).toFamily}
  {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (I := (U.toPrefix (hMR := hMR) (hFour := hFour) prices).toFamily)
    (prefixOnly (I := U.toPrefix (hMR := hMR) (hFour := hFour) prices) G) d)

noncomputable def alignedMatchingEnergy (L : ℕ) (B : Finset ℤ) (E : Finset (ScaleAtom L)) (j : Fin 2) :=
  diagonalIntegral (tensorLaw (onBlocks E (middleProductMatching hW L j false) ((productionData H).R.law paperTail L))) (Fₗ L B)

noncomputable def mergingEnergy (L : ℕ) (B : Finset ℤ) (E : Finset (ScaleAtom L)) (j : Fin 2) :=
  diagonalIntegral (tensorLaw (onBlocks E (fun a => middleProductMatching hW L j false a+
    middleProductEpsilon L a • middleProductMatching hW L j true a) ((productionData H).R.law paperTail L))) (Fₗ L B)

noncomputable def productSelectionMain (L : ℕ) (B : Finset ℤ) (E : Finset (ScaleAtom L)) :=
  (1+scaleU blockScale M₀ Qc stageTau L)*(∏ a∈E,selectionFactor decay paperTail (productionData H).S.selPre L a)*(productionData H).Y L B

/-- Both aligned fold products are dominated by the two matching products
with their corresponding merged errors. Outside blocks retain the reference. -/
theorem physical_product_polarization (L : ℕ) (B : Finset ℤ) (E : Finset (ScaleAtom L)) (hm : MiddleSupport E) :
    alignedFoldEnergy U H L B E 0+alignedFoldEnergy U H L B E 1 ≤
      mergingEnergy U H L B E 0+mergingEnergy U H L B E 1 := by
  classical
  let O := (productionData H).R.law paperTail L
  let Q (j : Fin 2) := onBlocks E (fun a => middleProductMatching hW L j false a+
    middleProductEpsilon L a • middleProductMatching hW L j true a) O
  let K (j : Fin 2) := onBlocks E (middleProductFold hW L j) O
  let cut := firstChamberCut 0
  have br (a : ScaleAtom L) : cut.Bracket (Q 0 a) (K 0 a) (Q 1 a) ∧ cut.Bracket (Q 1 a) (K 1 a) (Q 0 a) := by
    by_cases ha : a∈E
    · simp only [Q,K,onBlocks,ha,ite_true]
      obtain ⟨b,i,rfl,hs⟩ := hm a ha
      simpa only [middleProductMatching,middleProductFold,middleProductEpsilon,hs,Bool.false_eq_true,ite_false,ite_true]
        using physical_matching_brackets A hs (blockNonempty hW b)
    · simp only [Q,K,onBlocks,ha,ite_false]
      have hb := ((productionData H).law_positive (Or.inl ⟨0,rfl⟩) L a).bracket_self
      exact ⟨hb,hb⟩
  have h0 := abs_energy_le_of_brackets (fun a => (br a).1) (Fₗ L B)
  have h1 := abs_energy_le_of_brackets (fun a => (br a).2) (Fₗ L B)
  set x := mergingEnergy U H L B E 0
  set y := mergingEnergy U H L B E 1
  have hx : 0≤x := (ReflectionCut.Positive.tensor (fun a => (br a).1.left_positive)).diagonal_nonneg (Fₗ L B)
  have hy : 0≤y := (ReflectionCut.Positive.tensor (fun a => (br a).2.left_positive)).diagonal_nonneg (Fₗ L B)
  change |alignedFoldEnergy U H L B E 0| ≤ √x*√y at h0
  change |alignedFoldEnergy U H L B E 1| ≤ √y*√x at h1
  exact (add_le_add ((le_abs_self _).trans h0) ((le_abs_self _).trans h1)).trans
    (by nlinarith only [sq_nonneg (√x-√y),Real.sq_sqrt hx,Real.sq_sqrt hy])

/-- The true nonempty merge terms are paid jointly through their exact
product mass and simultaneous production on the same support. -/
theorem physical_product_matching_merges :
    ∃ c : ℝ,0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y (fun L B =>
      ∀ E : Finset (ScaleAtom L),E.Nonempty → MiddleSupport E → ∀ j : Fin 2,
        mergingEnergy U H L B E j-alignedMatchingEnergy U H L B E j ≤
          productMergeMass L E*(productSelectionMain U H L B E+c*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B)) := by
  obtain ⟨c,hc,ht⟩ := physical_prefix_units U H
  refine ⟨c,hc,?_⟩
  filter_upwards [ht] with L hL
  intro C hC hi B hB hY E hE hm j
  let O := (productionData H).R.law paperTail L
  let M := middleProductMatching hW L j
  apply energy_merge_le O (M false) (M true) E (middleProductEpsilon L) (middleProductEpsilon_nonneg L) (Fₗ L B)
  intro f _ hf
  apply hL C hC hi B hB hY E _ hE
  · intro t ht
    obtain ⟨b,i,he,_⟩ := hm _ ht
    cases he
  · intro a ha
    cases ht : f a
    · simpa only [ht,Bool.false_eq_true,ite_false,onBlocks,ha,ite_true] using matching_unit hW L hm a ha j false
    · simpa only [ht,ite_true] using matching_unit hW L hm a ha j true
  · intro a ha
    have hn : f a≠true := fun h => ha (hf a h)
    simp only [hn,ite_false,onBlocks,ha,Bool.false_eq_true,O]

/-- Both signs of each actual matching energy obey the plain squared-step
bound. This permits exact accounting for any imbalance of the two coefficient totals. -/
theorem physical_aligned_matching_abs :
    ∃ c : ℝ,0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y (fun L B =>
      ∀ E : Finset (ScaleAtom L),E.Nonempty → MiddleSupport E → ∀ j : Fin 2,
        |alignedMatchingEnergy U H L B E j| ≤ productOrbitMain U H L B E+
          c*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B) := by
  obtain ⟨c,hc,ht⟩ := physical_plain_small H
  refine ⟨c,hc,?_⟩
  filter_upwards [ht,physicalPrefix_small U H] with L hL ps
  intro C hC hi B hB hY E hE hm j
  let K := onBlocks E (middleProductMatching hW L j false) ((productionData H).R.law paperTail L)
  have hK (a : ScaleAtom L) (ha : a∈E) : UnitInsertion (K a) := by
    simpa only [K,onBlocks,ha,ite_true] using matching_unit hW L hm a ha j false
  have hpre (t : PaperJt L) : Sum.inr t∉E := by
    intro ht
    obtain ⟨b,i,he,_⟩ := hm _ ht
    cases he
  have h := hL C hC hi B hB hY E K hE (fun a ha => (hK a ha).positive) (fun a ha => (hK a ha).moment)
    (fun a ha => ite_eq_right ha) (ps E hpre)
  have hvar : selectionVariation L E K=1 := prod_eq_one (fun a _ =>
    (sum_abs_lawDensity_eq_mass _ (hK a.val a.property).positive.1).trans (hK a.val a.property).mass_one)
  rw [hvar,one_mul] at h
  exact h.trans_eq (by unfold productOrbitMain;ring)

/-- Joint lower price for both native matching orientations, without
division by the upper square-step bound for either orientation. -/
theorem physical_product_matching_restoration (ao : Target.AhlgrenOno) (roots : TiltedPrimeRows) :
    ∃ c : ℝ,0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y (fun L B =>
      ∀ E : Finset (ScaleAtom L),E.Nonempty → MiddleSupport E →
        productRestoredPrice U H L B E 0+productRestoredPrice U H L B E 1-2*productMergeMass L E*productSelectionMain U H L B E ≤
        alignedMatchingEnergy U H L B E 0+alignedMatchingEnergy U H L B E 1+
          (2*(2*productExcessMass hW L E+1)+2*productMergeMass L E)*(c*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B)) := by
  obtain ⟨c,hc,ht⟩ := physical_product_fold_restoration U H ao roots
  obtain ⟨v,hv,hs⟩ := physical_product_matching_merges U H
  refine ⟨max c v,hc.trans (le_max_left ..),?_⟩
  filter_upwards [ht,hs] with L hL hS
  intro C hC hi B hB hY E hE hm
  let e (k : ℝ) := k*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B
  have hle {k t : ℝ} (h : k≤t) : e k≤e t := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (density_nonneg _ _)
  have hfac : 0≤2*productExcessMass hW L E+1 := by
    have hh : 0≤productExcessMass hW L E := sub_nonneg.mpr ((show (1:ℝ)=∏ _a∈E,(1:ℝ) by simp).le.trans
      (prod_le_prod₀ (fun _ _ => zero_le_one) (fun a ha => by
        obtain ⟨b,i,rfl,hs⟩ := hm a ha
        simp only [middleFactor,hs,Bool.false_eq_true,ite_false]
        exact le_add_of_nonneg_right (physical_nonroot_mass_pos i (blockNonempty hW b)).le)))
    linarith
  have hrc := mul_le_mul_of_nonneg_left (hle (le_max_left c v)) hfac
  have hrv := mul_le_mul_of_nonneg_left (hle (le_max_right c v)) (productMergeMass_nonneg L E)
  have f0 := hL C hC hi B hB hY E hE hm 0
  have f1 := hL C hC hi B hB hY E hE hm 1
  have m0 := hS C hC hi B hB hY E hE hm 0
  have m1 := hS C hC hi B hB hY E hE hm 1
  have p := physical_product_polarization U H L B E hm
  dsimp only [e] at hrc hrv
  linarith only [f0,f1,m0,m1,p,hrc,hrv]

end Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle
