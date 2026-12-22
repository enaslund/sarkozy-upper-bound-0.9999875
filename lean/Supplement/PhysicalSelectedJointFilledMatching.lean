module

public import Supplement.PhysicalSelectedJointMatchingEnergy

/-! Restore the H correction to the two native matching records using the
actual two-layer half marginal on each one-layer diagonal. -/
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

noncomputable def matchingFillWeight (b : Blk) (i : Fin 33) (hn : MiddleNonempty (primes b)) :=
  let D := jointFrame b i hn
  D.P⁻¹*D.hCoef

theorem matchingFillWeight_nonneg (b : Blk) (i : Fin 33) (hn : MiddleNonempty (primes b)) : 0 ≤ matchingFillWeight b i hn := by
  let D := jointFrame b i hn
  have hb : 3<D.b := by
    change 3<(blockLeast b : ℝ)
    exact_mod_cast (show 3<blockLeast b by have := two_pow_24_le_blockLeast b; omega)
  exact mul_nonneg (inv_nonneg.mpr D.P_pos.le) (D.hCoef_nonneg hb)

theorem matchingSide_eq_diag (b : Blk) (i : Fin 33) (hn : MiddleNonempty (primes b)) (j : Fin 2) :
    let D := jointFrame b i hn
    sideRec D (.inr j) = D.diag .S j := by
  intro D
  apply LinearMap.ext
  intro f
  change env D.F (true,⟨.S,j⟩) f = _
  rw [middle_diagonal_eq,←FiniteLaw.expect_eq_signedIntegral]
  exact (matching_diagonal_eq hn ((root i).law _ hn) j f).trans (by rw [FiniteLaw.expect_eq_signedIntegral]; rfl)

/-- Each summand of H is the actual matching diagonal, so the normalized pair
of old matching laws below it has the unaltered filling coefficient. -/
theorem matchingFill_below (b : Blk) (i : Fin 33) (hn : MiddleNonempty (primes b)) :
    let D := jointFrame b i hn
    reservedCut.Below (matchingFillWeight b i hn • (oldMatching b i hn 0+oldMatching b i hn 1)) (D.P⁻¹ • D.Hdiag) := by
  intro D
  have hj (j : Fin 2) : reservedCut.Below (oldMatching b i hn j) (D.diag .S j) :=
    (matchingSide_eq_diag b i hn j) ▸ oldMatching_below_side b i hn j
  have hh := ((hj 0).add (hj 1)).smul (matchingFillWeight_nonneg b i hn)
  change reservedCut.Positive (_-_)
  rw [FrameData.Hdiag,smul_smul]
  change reservedCut.Positive (matchingFillWeight b i hn • _-_)
  convert hh using 1
  module

noncomputable def filledMatchingWeight (w : Target.Weil) (b : Blk) (i : Fin 33) (hn : MiddleNonempty (primes b)) :=
  commonMatchingWeight w b i hn + matchingFillWeight b i hn

noncomputable def filledMatchingCharge (w : Target.Weil) (b : Blk) (i : Fin 33) (hn : MiddleNonempty (primes b)) :=
  2*filledMatchingWeight w b i hn*matchingEpsilon b i

theorem filledMatchingWeight_nonneg (w : Target.Weil) (b : Blk) (i : Fin 33) (hn : MiddleNonempty (primes b)) :
    0 ≤ filledMatchingWeight w b i hn := add_nonneg (commonMatchingWeight_nonneg ..) (matchingFillWeight_nonneg ..)

theorem filledMatchingCharge_nonneg (w : Target.Weil) (b : Blk) (i : Fin 33) (hn : MiddleNonempty (primes b)) :
    0 ≤ filledMatchingCharge w b i hn := mul_nonneg (mul_nonneg (by norm_num) (filledMatchingWeight_nonneg ..)) (epsilon_nonneg b i)

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A) {G : Refinement (U.toPrefix (hMR := hMR) (hFour := hFour) prices).toFamily}
  {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (I := (U.toPrefix (hMR := hMR) (hFour := hFour) prices).toFamily)
    (prefixOnly (I := U.toPrefix (hMR := hMR) (hFour := hFour) prices) G) d)

private theorem filled_pair {x y t d k u ε m h : ℝ} (hk : 0 ≤ k+u) (hp : x ≤ y+2*ε*(t+d))
    (hM : m=k*y) (hH : u*y ≤ h) : (k+u)*x-(2*(k+u)*ε)*t ≤ (m+h)+(2*(k+u)*ε)*d := by
  have hh := mul_le_mul_of_nonneg_left hp hk
  nlinarith only [hh,hM,hH]

theorem physical_filled_matching_energy :
    ∃ c : ℝ,0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y (fun L B =>
      ∀ (b : Blk) (i : Fin 33), blockSite b=.inl i →
      let hn := blockNonempty hW b
      let D := jointFrame b i hn
      let Y := oneBlockEnergy H L B (.inl (.inr b))
      let k := filledMatchingWeight hW b i hn
      let V := filledMatchingCharge hW b i hn
      k*(Y (oldFold b i hn 0)+Y (oldFold b i hn 1))-V*foldOrbitMain U H L B b ≤
        (Y (matchingMean b i hn (physicalFolds hW b))+Y (D.P⁻¹ • D.Hdiag))+V*(c*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B)) := by
  obtain ⟨c,hc,ht⟩ := physical_matching_pair U H
  refine ⟨c,hc,?_⟩
  filter_upwards [ht] with L hL
  intro C hC hi B hB hY b i hs hn D Y k V
  let u := matchingFillWeight b i hn
  let m := commonMatchingWeight hW b i hn
  let E (j : Fin 2) := Y (oldMatching b i hn j)
  have hfill := oneBlockEnergy_nonneg H L B (.inl (.inr b)) (Or.inr (Or.inr rfl)) _ (matchingFill_below b i hn)
  change 0 ≤ Y ((D.P⁻¹ • D.Hdiag)-u • (oldMatching b i hn 0+oldMatching b i hn 1)) at hfill
  simp only [map_sub,map_smul,map_add,smul_eq_mul,sub_nonneg] at hfill
  have hmean : Y (matchingMean b i hn (physicalFolds hW b)) = m*(E 0+E 1) := by
    rw [matchingMean,Fin.sum_univ_two,map_add,map_smul,map_smul,mul_add]
    change matchingWeight (hW:=hW) b i hn 0 * E 0+matchingWeight (hW:=hW) b i hn 1 * E 1 = _
    rw [matchingWeight_eq_common hW b i hn 1]; rfl
  let T := foldOrbitMain U H L B b
  let d := c*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B
  let x := Y (oldFold b i hn 0)+Y (oldFold b i hn 1)
  let y := E 0+E 1
  have hp : x ≤ y+2*matchingEpsilon b i*(T+d) := hL C hC hi B hB hY b i hs
  have hf : u*y ≤ Y (D.P⁻¹ • D.Hdiag) := by simpa only [map_smul,smul_eq_mul] using hfill
  exact filled_pair (k:=m) (u:=u) (filledMatchingWeight_nonneg hW b i hn) hp hmean hf

end Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle
