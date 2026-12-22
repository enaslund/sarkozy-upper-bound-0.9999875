module

public import Supplement.PhysicalSelectedJointProductRows

/-! Quantitative restoration on a common actual middle fold at every
nonempty support. The joint chi-square uses only the 33 certified physical
row prices, and the error is linear in the true excess root mass. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle

open Filter Finset Function Sarkozy.TheoremC Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor
  Sarkozy.MainAnchor Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.PartV Sarkozy.PaperFrame Sarkozy.DensityFibre
  Sarkozy.BlockSpecPaper Sarkozy.RecordInduction.BlockClosing Sarkozy.RecordInduction.Production
  Sarkozy.FourierArithmetic Sarkozy.Structured Sarkozy.Comparison Sarkozy.RecordExpansion Sarkozy.OpsVariance
  Sarkozy.Variance Sarkozy.Functional Sarkozy.DensityChain2 Sarkozy.DensityChain Sarkozy.IndexSupport
  Sarkozy.FirstStagePaper Sarkozy.MiddleRecords Sarkozy.Labellings Sarkozy.SignedComponents
  Sarkozy.EnvelopeInputs Sarkozy.EnvelopeEnergiesPaper Sarkozy.DensityUpgrade Sarkozy.MiddleComparison
  Sarkozy.TheoremCBlock Sarkozy.PartVRecords Sarkozy.DensityMoments

set_option synthInstance.maxSize 1024
attribute [local instance] orbitAtomGroup

local notation "blocks" => paperAtomMap blockMap
local notation "mods" => crtModuli paperM0 blocks paperTail
local notation "M₀" => modulus paperPr paperH
local notation "Qc" => cliqueConstant paperM0 paperEP

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A) {G : Refinement (U.toPrefix (hMR := hMR) (hFour := hFour) prices).toFamily}
  {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (I := (U.toPrefix (hMR := hMR) (hFour := hFour) prices).toFamily)
    (prefixOnly (I := U.toPrefix (hMR := hMR) (hFour := hFour) prices) G) d)

noncomputable def productExcessMass (w : Target.Weil) (L : ℕ) (E : Finset (ScaleAtom L)) :=
  (∏ a∈E,(1+mass (middleFactor w L false a)))-1

noncomputable def productRootCarry (L : ℕ) (B : Finset ℤ) (E : Finset (ScaleAtom L)) :=
  let h := productExcessMass hW L E
  let C := ∏ a∈E,selectionFactor decay paperTail (productionData H).S.selPre L a
  let Y := (productionData H).Y L B
  max 0 ((1+h)*Y-h*((1+scaleU blockScale M₀ Qc stageTau L)*C*Y))

noncomputable def productOrbitMain (L : ℕ) (B : Finset ℤ) (E : Finset (ScaleAtom L)) :=
  (1+scaleU blockScale M₀ Qc stageTau L)*(productionData H).Y L B*((stepR (mods L) E 1:ℕ):ℝ)^decay

/-- The two available branches on the whole support, prior to the reserved-cut
spectral contraction. Uniform supports use both explicit range and variance. -/
noncomputable def productRestoredPrice (L : ℕ) (B : Finset ℤ) (E : Finset (ScaleAtom L)) (j : Fin 2) :=
  let x := productRootCarry U H L B E
  let T := productOrbitMain U H L B E
  let χ := (∏ a : {a // a∈E},(1+productPieceChi L a.val))-1
  let M := ∏ a : {a // a∈E},productPieceMaximum hW L j a.val
  max (x/M) (foldChiBranch x T χ)

private theorem carry_main_le {h A Y : ℝ} (hY : 0≤Y) (hh : 0≤h) (hA : Y≤A) :
    max 0 ((1+h)*Y-h*A) ≤ Y := max_le hY (by linarith only [mul_le_mul_of_nonneg_left hA hh])

private theorem range_price {x o m e M : ℝ} (hM : 1≤M) (hm : 0 ≤ m) (he : 0≤e)
    (h : x-m*e ≤ M*o) : x/M ≤ o+(2*m+1)*e := by
  apply (div_le_iff₀ (zero_lt_one.trans_le hM)).mpr
  have hp : m*e ≤ (2*m+1)*e*M := (mul_le_mul_of_nonneg_right (by linarith) he).trans
    (le_mul_of_one_le_right (mul_nonneg (by linarith) he) hM)
  linarith only [h,hp]

/-- Every nonempty set of selected middle atoms admits restoration for each
of the two homogeneous fold orientations. Both means, the second moment,
the root extraction and all row bounds are supplied by the physical records. -/
theorem physical_product_fold_restoration (ao : Target.AhlgrenOno) (roots : TiltedPrimeRows) :
    ∃ c : ℝ,0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y (fun L B =>
      ∀ E : Finset (ScaleAtom L),E.Nonempty → MiddleSupport E → ∀ j : Fin 2,
        productRestoredPrice U H L B E j ≤ alignedFoldEnergy U H L B E j+
          (2*productExcessMass hW L E+1)*(c*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B)) := by
  classical
  obtain ⟨cr,hcr,tr⟩ := physical_root_carries_product U H
  obtain ⟨cf,hcf,tf⟩ := physical_fold_product_L2 H
  refine ⟨cr+cf,add_nonneg hcr hcf,?_⟩
  filter_upwards [tr,tf,physicalPrefix_small U H] with L pr pf ps
  intro C hc hi B hb hy E hE hm j
  let cut := firstChamberCut (foldCutA j)
  let ν := FiniteLaw.tensor (fun a : {a // a∈E} => middleProductHalf hW L j true a.val)
  let μ := FiniteLaw.tensor (fun a : {a // a∈E} => middleProductHalf hW L j false a.val)
  let η := foldOrbitProduct H L B E cut
  let er (c : ℝ) := c*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B
  let e := er (cr+cf)
  let Y := (productionData H).Y L B
  let u := scaleU blockScale M₀ Qc stageTau L
  let CX := ∏ a∈E,selectionFactor decay paperTail (productionData H).S.selPre L a
  let h := productExcessMass hW L E
  let x := productRootCarry U H L B E
  let T := productOrbitMain U H L B E
  let M := ∏ a : {a // a∈E},productPieceMaximum hW L j a.val
  let χ := (∏ a : {a // a∈E},(1+productPieceChi L a.val))-1
  have hnn (a) (ha : a∈E) : 0 ≤ mass (middleFactor hW L false a) := by
    obtain ⟨b,i,rfl,hs⟩ := hm a ha
    simpa only [middleFactor,hs,Bool.false_eq_true,ite_false] using (physical_nonroot_mass_pos i (blockNonempty hW b)).le
  have hh : 0≤h := sub_nonneg.mpr (show (1:ℝ) ≤ ∏ a∈E,(1+mass (middleFactor hW L false a)) from
    (show (1:ℝ)=∏ _a∈E,(1:ℝ) by simp).le.trans
      (prod_le_prod₀ (fun _ _ => zero_le_one) (fun a ha => le_add_of_nonneg_right (hnn a ha))))
  have hCX : 1≤CX := (show (1:ℝ)=∏ _a∈E,(1:ℝ) by simp).le.trans
    (prod_le_prod₀ (fun _ _ => zero_le_one) (fun a _ => (productionData H).one_le_selectionFactor (by norm_num [decay]) L a))
  have hY : 0≤Y := (Param.counterexample_pos params hc hy).le
  have hu : 0≤u := scaleU_nonneg blockScale M₀ Qc stageTau L
  have hA : Y ≤ (1+u)*CX*Y := le_mul_of_one_le_left hY (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right hu) hCX)
  have hx : x≤Y := carry_main_le hY hh hA
  have hT : x≤T := hx.trans ((le_mul_of_one_le_left hY (le_add_of_nonneg_right hu)).trans
    (le_mul_of_one_le_right (mul_nonneg (by linarith only [hu]) hY)
      (Real.one_le_rpow (by exact_mod_cast leastSquare_pos _) (by norm_num [decay]))))
  have hη (z) : 0≤η z := foldOrbitProduct_nonneg H L B E cut (isFamilyCut_fold j) z
  have hem {c t : ℝ} (h : c≤t) : er c≤er t := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (density_nonneg _ _)
  have he : 0≤e := mul_nonneg (mul_nonneg (add_nonneg hcr hcf) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (density_nonneg _ _)
  obtain ⟨hr,hf⟩ := physical_aligned_fold_means U H L B E hm j
  have carry := (pr C hc hi B hb hy E hE hm).trans hr
  have hsum : (∏ a∈E,(1+mass (middleFactor hW L false a)))=1+h := by dsimp only [h,productExcessMass];ring
  rw [hsum] at carry
  have hraw : (1+h)*Y-h*((1+u)*CX*Y)-h*er cr≤ν.expect η := by
    apply le_trans _ carry
    dsimp only [Y,er,u,CX];ring_nf
    rfl
  have extra : x-h*e≤ν.expect η := by
    rw [sub_le_iff_le_add]
    exact max_le (add_nonneg (ν.expect_nonneg hη) (mul_nonneg hh he))
      (sub_le_iff_le_add.mp ((sub_le_sub_left (mul_le_mul_of_nonneg_left (hem (le_add_of_nonneg_right hcf)) hh) _).trans hraw))
  have hpre (k : PaperJt L) : Sum.inr k ∉ E := by
    intro hk; obtain ⟨b,i,heq,_⟩ := hm _ hk;cases heq
  have h2 : √(μ.expect (fun z => η z^2))≤T+e := by
    apply (pf C hc hi B hb hy E cut _ hE (isFamilyCut_fold j) (middle_product_mixed hW L E hm j) (ps E hpre)).trans
    exact add_le_add le_rfl (hem (le_add_of_nonneg_left hcr))
  obtain ⟨hac,hχ,hM,hdom⟩ := actual_product_row_prices hW ao roots L E hm j
  have hnu : ν.expect η ≤ M*μ.expect η := by
    unfold FiniteLaw.expect;rw [mul_sum]
    exact sum_le_sum fun z _ => (mul_le_mul_of_nonneg_right (hdom z) (hη z)).trans_eq (mul_assoc ..)
  unfold productRestoredPrice
  rw [hf]
  apply max_le
  · exact range_price hM hh he (extra.trans hnu)
  · have lower := chiBranch_le_fold_mean μ ν hac η hη (le_max_left 0 _) hT (mul_nonneg hh he) he hχ extra h2
    exact lower.trans_eq (congrArg (μ.expect η+·) (by ring))

end Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle
