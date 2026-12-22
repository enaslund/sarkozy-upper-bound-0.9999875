module

public import Supplement.PhysicalSelectedJointMatchingOrder
public import Sarkozy.OpsVariance.MatchPrice

/-! Single-site production on both aligned matching records and their two
polarization merges, using their native moment and original selection. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle

open Filter Finset Function Sarkozy.TheoremC Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor
  Sarkozy.MainAnchor Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.PartV Sarkozy.PaperFrame Sarkozy.DensityFibre
  Sarkozy.BlockSpecPaper Sarkozy.RecordInduction.BlockClosing Sarkozy.RecordInduction.Production
  Sarkozy.FourierArithmetic Sarkozy.Structured Sarkozy.Comparison Sarkozy.RecordExpansion Sarkozy.OpsVariance
  Sarkozy.Variance Sarkozy.Functional Sarkozy.DensityChain2 Sarkozy.DensityChain Sarkozy.IndexSupport
  Sarkozy.FirstStagePaper Sarkozy.MiddleRecords Sarkozy.Labellings Sarkozy.SignedComponents Sarkozy.SignedDecomp
  Sarkozy.EnvelopeInputs Sarkozy.EnvelopeEnergiesPaper Sarkozy.DensityUpgrade Sarkozy.MiddleComparison
  Sarkozy.TheoremCBlock Sarkozy.PartVRecords Sarkozy.MiddleRefinement

private theorem signedIntegral_moment {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] (μ : FiniteLaw (Slot → X))
    {q : ℝ} (h : MixedLpBound μ q 1) : SelectedWeightMoment (lawDensity (signedIntegral μ.weight)) q 1 := by
  intro f
  simp only [Structured.lawDensity_signedIntegral_eq,abs_of_nonneg (μ.nonneg _)]
  exact h f

theorem epsilon_nonneg (b : Blk) (i : Fin 33) : 0 ≤ matchingEpsilon b i := by
  obtain ⟨_,_,_,_,_,hf,_,hh,_⟩ := CompletionData.record_nonneg i
  apply mul_nonneg _ (BlockSpecPaper.blockScale_pos b).le
  change (0 : ℝ) ≤ ((CompletionData.record i).f₂ : ℝ)+((CompletionData.record i).h₂ : ℝ)
  exact_mod_cast add_nonneg hf hh

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A) {G : Refinement (U.toPrefix (hMR := hMR) (hFour := hFour) prices).toFamily}
  {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (I := (U.toPrefix (hMR := hMR) (hFour := hFour) prices).toFamily)
    (prefixOnly (I := U.toPrefix (hMR := hMR) (hFour := hFour) prices) G) d)

/-- The actual positive records of every two-layer nonroot pattern have the
unweighted squared-step price, including the two matching and merge records. -/
theorem physical_twoLayer_nonroot_E1 :
    ∃ c : ℝ,0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y (fun L B =>
      ∀ (b : Blk) (i : Fin 33), blockSite b=.inl i → ∀ (t : PType), t ≠ .L → ∀ j : t.Pat,
      let a : ScaleAtom L := .inl (.inr b)
      let hn := blockNonempty hW b
      let μ := midComponent (jointFrame b i hn).F (true,⟨t,j⟩)
      |oneBlockEnergy H L B a (signedIntegral μ.weight)| ≤ foldOrbitMain U H L B b+
        c*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B) := by
  obtain ⟨c,hc,ht⟩ := physical_weighted_singleton H
  refine ⟨c,hc,?_⟩
  filter_upwards [ht,physicalPrefix_small U H] with L hL hsmall
  intro C hC hi B hB hY b i hs t hnt j a hn μ
  let ρ := (root i).law (primes b) hn
  let k : MidIdx := (true,⟨t,j⟩)
  have hk : k≠OpsVariance.rootIdx := fun h => hnt (congrArg (fun v : MidIdx => v.2.1) h)
  have hp (v) : 64≤primes b v := (by decide : 64≤2^24).trans ((table_check i).1.trans (blockPrimes_mem_piece hs v).1)
  have hgood : MixedLpBound μ 66 1 := nonroot_good_moment (primes b) hp hn ρ k hk rfl
  have hunit := hgood.mono_exponent zero_le_one (by norm_num) (by norm_num [params] : (66:ℝ)≤72/params.densityExponent)
  have hrecord := isPositiveRecord_signedIntegral μ (nonroot_uniform (primes b) hn ρ k hk)
  have hmain := hL C hC hi B hB hY a (signedIntegral μ.weight) 1 hrecord zero_le_one (signedIntegral_moment μ hunit)
    (hsmall {a} (fun _ => by simp [a]))
  have hm : mass (signedIntegral μ.weight) = 1 := mass_signedIntegral μ
  simpa only [hm,one_mul,mul_one,foldOrbitMain,a] using hmain

noncomputable def matchingWeight (b : Blk) (i : Fin 33) (hn : MiddleNonempty (primes b)) (j : Fin 2) :=
  matchPrice (jointFrame b i hn) (jointReplacements b i hn (physicalFolds hW b)) j

noncomputable def commonMatchingWeight (w : Target.Weil) (b : Blk) (i : Fin 33) (hn : MiddleNonempty (primes b)) :=
  matchingWeight (hW:=w) b i hn 0

/-- The slot shift equates both native comparison prices, including the maximum
with the fixed lower price for each parity. -/
theorem matchingWeight_eq_common (w : Target.Weil) (b : Blk) (i : Fin 33) (hn : MiddleNonempty (primes b)) (j : Fin 2) :
    matchingWeight (hW:=w) b i hn j = commonMatchingWeight w b i hn := by
  let R := jointReplacements b i hn (physicalFolds w b)
  have hi (e : ChangeType) : R.piT (.inl (.inr (.inl j))) e=R.piT (.inl (.inr (.inl 0))) e :=
    piT_match_eqM (primes b) (classThree_blockPrimes b) hn ((root i).law _ hn) (pieceWeights i) (pieceInputs i)
      (by positivity : 0 ≤ 1/√(blockLeast b:ℝ)) (firstInputs.bmin b) (physicalFolds w b) MainFinal2.tPaper_nonneg
      MainFinal2.tPaper_le_one (firstInputs.bmin b) (prices i).sF (prices i).aF (prices i).ℓ (prices i).sE (prices i).aE j 0 e
  exact congrArg₂ (·+·) (hi .sym) (hi .skew)

/-- The two native merge charges from chamber polarization. -/
noncomputable def matchingCharge (w : Target.Weil) (b : Blk) (i : Fin 33) (hn : MiddleNonempty (primes b)) :=
  2*commonMatchingWeight w b i hn*matchingEpsilon b i

theorem commonMatchingWeight_nonneg (w : Target.Weil) (b : Blk) (i : Fin 33) (hn : MiddleNonempty (primes b)) :
    0 ≤ commonMatchingWeight w b i hn := matchPrice_nonneg ..

theorem matchingCharge_nonneg (w : Target.Weil) (b : Blk) (i : Fin 33) (hn : MiddleNonempty (primes b)) : 0 ≤ matchingCharge w b i hn :=
  mul_nonneg (mul_nonneg (by norm_num) (commonMatchingWeight_nonneg ..)) (epsilon_nonneg b i)

/-- The original matching energies recover the two old folds, paying precisely
two genuine merge records at their squared-step price. -/
theorem physical_matching_pair :
    ∃ c : ℝ,0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y (fun L B =>
      ∀ (b : Blk) (i : Fin 33), blockSite b=.inl i →
      let hn := blockNonempty hW b
      let Y := oneBlockEnergy H L B (.inl (.inr b))
      Y (oldFold b i hn 0)+Y (oldFold b i hn 1) ≤ Y (oldMatching b i hn 0)+Y (oldMatching b i hn 1)+
        2*matchingEpsilon b i*(foldOrbitMain U H L B b+c*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B)) := by
  obtain ⟨c,hc,ht⟩ := physical_twoLayer_nonroot_E1 U H
  refine ⟨c,hc,?_⟩
  filter_upwards [ht] with L hL
  intro C hC hi B hB hY b i hs hn Y
  let a : ScaleAtom L := .inl (.inr b)
  let T := foldOrbitMain U H L B b
  let d := c*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B
  let ε := matchingEpsilon b i
  have hO := oneBlockEnergy_nonneg H L B a (Or.inl ⟨0,rfl⟩) _ (physical_matching_order A hs hn)
  change 0 ≤ Y (((oldMatching b i hn 0+oldMatching b i hn 1)+ε • (oldMerge b i hn 0+oldMerge b i hn 1))-(oldFold b i hn 0+oldFold b i hn 1)) at hO
  simp only [map_sub,map_add,map_smul,smul_eq_mul,sub_nonneg] at hO
  have hM (j : Fin 2) : Y (oldMerge b i hn j) ≤ T+d := (le_abs_self _).trans (hL C hC hi B hB hY b i hs .R (by decide) (j,j.castSucc))
  have hp := mul_le_mul_of_nonneg_left (add_le_add (hM 0) (hM 1)) (epsilon_nonneg b i)
  exact hO.trans (add_le_add le_rfl (hp.trans_eq (by ring)))

/-- The true weighted matching mean is bounded below by the sum of both old
fold energies, charging only the two polarization merges. -/
theorem physical_matching_energy :
    ∃ c : ℝ,0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y (fun L B =>
      ∀ (b : Blk) (i : Fin 33), blockSite b=.inl i →
      let hn := blockNonempty hW b
      let a : ScaleAtom L := .inl (.inr b)
      let Y := oneBlockEnergy H L B a
      let k := commonMatchingWeight hW b i hn
      let V := matchingCharge hW b i hn
      k*(Y (oldFold b i hn 0)+Y (oldFold b i hn 1))-V*foldOrbitMain U H L B b ≤
        Y (matchingMean b i hn (physicalFolds hW b)) + V*(c*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B)) := by
  obtain ⟨c,hc,ht⟩ := physical_matching_pair U H
  refine ⟨c,hc,?_⟩
  filter_upwards [ht] with L hL
  intro C hC hi B hB hY b i hs hn a Y k V
  let E (j : Fin 2) := Y (oldMatching b i hn j)
  have hpair := mul_le_mul_of_nonneg_left (hL C hC hi B hB hY b i hs) (commonMatchingWeight_nonneg hW b i hn)
  have hmean : Y (matchingMean b i hn (physicalFolds hW b)) = k*E 0+k*E 1 := by
    rw [matchingMean,Fin.sum_univ_two,map_add,map_smul,map_smul]
    change matchingWeight (hW:=hW) b i hn 0*E 0+matchingWeight (hW:=hW) b i hn 1*E 1 = _
    rw [matchingWeight_eq_common hW b i hn 1]; rfl
  rw [hmean]
  dsimp only [V,matchingCharge,k,E]
  linarith only [hpair]

end Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle
