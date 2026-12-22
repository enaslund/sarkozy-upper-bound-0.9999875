module

public import Supplement.PhysicalSelectedJointOldSingleton
public import Supplement.PhysicalSelectedJointSpectralFold
public import Supplement.PhysicalSelectedJointMatchingEnergy

/-! Numerical restoration for the pre-replacement measure of every native
singleton variance word, including both matching orientations. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair

open Filter Finset Function Sarkozy.TheoremC Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor
  Sarkozy.MainAnchor Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.PartV Sarkozy.PaperFrame Sarkozy.BlockSpecPaper
  Sarkozy.RecordInduction.BlockClosing Sarkozy.RecordInduction.Production Sarkozy.RecordExpansion Sarkozy.OpsVariance
  Sarkozy.Variance Sarkozy.FirstStagePaper Sarkozy.PartVRecords Sarkozy.SignedComponents Sarkozy.EnvelopeEnergiesPaper
  Sarkozy.MiddleRecords Sarkozy.TheoremCBlock Sarkozy.FourierArithmetic ChosenMiddle

private theorem individual_match {F E : Fin 2 → ℝ} {P T eps f d m : ℝ} (j : Fin 2)
    (hf : ∀ j,P ≤ F j+f) (hE : ∀ j,E j ≤ T+m)
    (hp : F 0+F 1 ≤ E 0+E 1+2*eps*(T+d)) :
    2*P-(1+2*eps)*T ≤ E j+(2*f+2*eps*d+m) := by
  fin_cases j
  · change 2*P-(1+2*eps)*T ≤ E 0+(2*f+2*eps*d+m)
    linarith only [hf 0,hf 1,hE 1,hp]
  · change 2*P-(1+2*eps)*T ≤ E 1+(2*f+2*eps*d+m)
    linarith only [hf 0,hf 1,hE 0,hp]

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A) {G : Refinement (U.toPrefix (hMR := hMR) (hFour := hFour) prices).toFamily}
  {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (I := (U.toPrefix (hMR := hMR) (hFour := hFour) prices).toFamily)
    (prefixOnly (I := U.toPrefix (hMR := hMR) (hFour := hFour) prices) G) d)

/-- Per-orientation lower estimate from both restored folds and one upper
estimate on the other old matching. The joint estimate retains the two
matching energies together at their sharper common price. -/
noncomputable def singletonMatchingPrice (L : ℕ) (B : Finset ℤ) (b : Blk) (i : Fin 33) :=
  2*spectralFoldPrice U H L B b i-(1+2*matchingEpsilon b i)*foldOrbitMain U H L B b

private noncomputable def singletonError (w : Target.Weil) (b : Blk) : ℝ :=
  match blockSite b with
  | .inl i => let hn := blockNonempty w b
    2*(2*mass (nonrootMeasure i hn)+1)+2*matchingEpsilon b i+1
  | .inr _ => 0

private theorem singletonError_nonneg (w : Target.Weil) (b : Blk) : 0 ≤ singletonError w b := by
  cases hs : blockSite b with
  | inl i =>
    rw [singletonError,hs]
    have hm := (physical_nonroot_mass_pos i (blockNonempty w b)).le
    have he := epsilon_nonneg b i
    positivity
  | inr u => simp [singletonError,hs]

private theorem gain_error {f eps A : ℝ} (hf : 0≤f) (he : 0≤eps) (hA : 2*f+2*eps+1≤A) :
    f≤A := by linarith

/-- Both selected old folds and both selected old matchings have numerical
one-block lower energies, uniformly over the finite prefix in the error. -/
theorem physical_old_singleton_prices (ao : Target.AhlgrenOno) (roots : TiltedPrimeRows) :
    ∃ c : ℝ,0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y (fun L B =>
      ∀ (b : Blk) (i : Fin 33),blockSite b=.inl i → ∀ j : Fin 2,
      let hn := blockNonempty hW b
      let Y := oneBlockEnergy H L B (.inl (.inr b))
      let d := c*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B
      spectralFoldPrice U H L B b i ≤ Y (oldFold b i hn j)+d ∧
      singletonMatchingPrice U H L B b i ≤ Y (oldMatching b i hn j)+d) := by
  obtain ⟨cF,hF,tF⟩ := physical_fold_chi_restoration U H ao
  obtain ⟨cP,hP,tP⟩ := physical_matching_pair U H
  obtain ⟨cE,hE,tE⟩ := physical_twoLayer_nonroot_E1 U H
  let c := cF+cP+cE
  let A := ∑ b,singletonError hW b
  have hc : 0≤c := add_nonneg (add_nonneg hF hP) hE
  have hA : 0≤A := sum_nonneg fun b _ => singletonError_nonneg hW b
  refine ⟨A*c,mul_nonneg hA hc,?_⟩
  filter_upwards [tF,tP,tE] with L pF pP pE
  intro C hC hi B hB hY b i hs j hn Y d
  let u := (L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B
  have hu : 0≤u := mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (density_nonneg _ _)
  let f := 2*mass (nonrootMeasure i hn)+1
  let eps := matchingEpsilon b i
  have hf : 0≤f := add_nonneg (mul_nonneg (by norm_num) (physical_nonroot_mass_pos i hn).le) zero_le_one
  have hep : 0≤eps := epsilon_nonneg b i
  have hg : 2*f+2*eps+1≤A := by
    have ag := single_le_sum (s:=univ) (f:=singletonError hW) (fun k _ => singletonError_nonneg hW k) (mem_univ b)
    calc 2*f+2*eps+1 = singletonError hW b := by rw [singletonError,hs]
         _ ≤ A := ag
  let T := foldOrbitMain U H L B b
  let P := spectralFoldPrice U H L B b i
  have deq : d=A*(c*u) := by dsimp only [d,u];ring
  have hcu : 0≤c*u := mul_nonneg hc hu
  have fcu (j : Fin 2) : P ≤ Y (oldFold b i hn j)+f*(c*u) := by
    have p := (spectralFoldPrice_le U H hs roots L B j).trans (pF C hC hi B hB hY b i hs j)
    apply p.trans; apply add_le_add le_rfl; apply mul_le_mul_of_nonneg_left _ hf
    rw [mul_assoc];exact mul_le_mul_of_nonneg_right (by dsimp [c];linarith) hu
  have ecu (j : Fin 2) : Y (oldMatching b i hn j)≤T+c*u := by
    have p := (le_abs_self _).trans (pE C hC hi B hB hY b i hs .S (by decide) j)
    apply p.trans;apply add_le_add le_rfl
    rw [mul_assoc];exact mul_le_mul_of_nonneg_right (by dsimp [c];linarith) hu
  have pc := pP C hC hi B hB hY b i hs
  have pcu : Y (oldFold b i hn 0)+Y (oldFold b i hn 1) ≤ Y (oldMatching b i hn 0)+Y (oldMatching b i hn 1)+2*eps*(T+c*u) := by
    apply pc.trans; apply add_le_add le_rfl; apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) hep)
    apply add_le_add le_rfl;rw [mul_assoc];exact mul_le_mul_of_nonneg_right (by dsimp [c];linarith) hu
  rw [deq]
  refine ⟨(fcu j).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (gain_error hf hep hg) hcu)),?_⟩
  have hm := individual_match j fcu ecu pcu
  apply hm.trans; apply add_le_add le_rfl
  exact (le_of_eq (by ring : 2*(f*(c*u))+2*eps*(c*u)+(c*u)=(2*f+2*eps+1)*(c*u))).trans
    (mul_le_mul_of_nonneg_right hg hcu)

end Sarkozy.RecordInduction.Selected.Repair
