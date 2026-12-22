module

public import Supplement.PhysicalSelectedJointRootReference
public import Supplement.PhysicalSelectedJointRootMoment

/-! Expansion of an arbitrary selected set of middle references using the
actual normalized nonroot packets and the unit-moment root laws. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair

open Filter Finset Function Sarkozy.TheoremC Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor
  Sarkozy.MainAnchor Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.PartV Sarkozy.PaperFrame Sarkozy.DensityFibre
  Sarkozy.BlockSpecPaper Sarkozy.RecordInduction.BlockClosing Sarkozy.RecordInduction.Production
  Sarkozy.BracketEnergy Sarkozy.EnvelopeEnergiesPaper Sarkozy.FourierArithmetic Sarkozy.Structured
  Sarkozy.DensityChain Sarkozy.DensityChain2 Sarkozy.IndexSupport Sarkozy.EnvelopeInputs Sarkozy.Functional
  Sarkozy.EnvelopeSteps Sarkozy.Comparison Sarkozy.RecordExpansion Sarkozy.OpsVariance Sarkozy.Variance
  Sarkozy.TheoremCBlock Sarkozy.MainFinal Sarkozy.DensityUpgrade Sarkozy.SignedComponents
  Sarkozy.FirstStagePaper Sarkozy.MiddleRecords Sarkozy.PartVRecords
open scoped Topology

local notation "blocks" => paperAtomMap blockMap
local notation "mods" => crtModuli paperM0 blocks paperTail
local notation "M₀" => modulus paperPr paperH
local notation "Qc" => cliqueConstant paperM0 paperEP
local notation "Fₗ" => blockLift paperM0 blocks paperTail

/-- Unit-mass records with uniform marginals and the selected mixed moment. -/
structure UnitInsertion {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] (K : SlotMeasure X) : Prop where
  positive : IsPositiveRecord K
  mass_one : mass K = 1
  moment : ∀ hv : 0 < totalVariation (lawDensity K),MixedLpBound (variationLaw _ hv) (72/params.densityExponent) 1

/-- A positive probability record with uniform marginals and the required mixed moment. -/
theorem UnitInsertion.of_law {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] (μ : FiniteLaw (Slot → X))
    (hu : HasUniformMarginals μ) (hm : MixedLpBound μ (72/params.densityExponent) 1) :
    UnitInsertion (signedIntegral μ.weight) := by
  have hp := isPositiveRecord_signedIntegral μ hu
  have hmass : mass (signedIntegral μ.weight) = 1 := μ.expect_const 1
  refine ⟨hp,hmass,fun hv => ?_⟩
  have htv : totalVariation (lawDensity (signedIntegral μ.weight)) = 1 := (sum_abs_lawDensity_eq_mass _ hp.1).trans hmass
  have e : variationLaw _ hv = μ := by
    apply FiniteLaw.ext
    intro z
    change |lawDensity (signedIntegral μ.weight) z| / totalVariation _ = μ.weight z
    rw [htv,div_one,Structured.lawDensity_signedIntegral_eq,abs_of_nonneg (μ.nonneg z)]
  rwa [e]

private theorem unitScale {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] (K : SlotMeasure X)
    (hp : IsPositiveRecord K) (h : 0 < mass K)
    (hm : ∀ hv : 0 < totalVariation (lawDensity K),MixedLpBound (variationLaw _ hv) (72/params.densityExponent) 1) :
    UnitInsertion ((mass K)⁻¹ • K) := by
  let c := (mass K)⁻¹
  have hc : 0 ≤ c := inv_nonneg.mpr h.le
  have hpos := isPositiveRecord_smul hp hc
  have h1 : mass (c • K) = 1 := inv_mul_cancel₀ h.ne'
  refine ⟨hpos,h1,fun hv => ?_⟩
  have ht : totalVariation (lawDensity K) = mass K := sum_abs_lawDensity_eq_mass _ hp.1
  have hvK : 0 < totalVariation (lawDensity K) := ht.symm ▸ h
  have htv : totalVariation (lawDensity (c • K)) = 1 := (sum_abs_lawDensity_eq_mass _ hpos.1).trans h1
  have e : variationLaw _ hv = variationLaw _ hvK := by
    apply FiniteLaw.ext
    intro z
    change |lawDensity (c • K) z| / totalVariation _ = |lawDensity K z| / totalVariation _
    rw [htv,div_one,ht,RecordExpansion.lawDensity_smul,abs_mul,abs_of_nonneg hc,div_eq_inv_mul]
  rw [e]
  exact hm hvK

namespace ChosenMiddle

private theorem weightD_pos : ∀ i : Fin 33,0 < (CompletionData.record i).wD := by decide +kernel

theorem physical_nonroot_mass_pos {b : Blk} (i : Fin 33) (hn : MiddleNonempty (primes b)) :
    0 < mass (nonrootMeasure i hn) := by
  let r := 1/√(blockLeast b:ℝ)
  let j : MidIdx := (true,⟨.D,0⟩)
  have hr : 0 < r := one_div_pos.mpr (Real.sqrt_pos.mpr (blockLeast_pos b))
  have hj : j ∈ univ.erase OpsVariance.rootIdx := by decide
  have hw : 0 < midCoeff (pieceWeights i) r j := by
    change 0 < ((CompletionData.record i).wD:ℝ)*r^1
    rw [pow_one]
    exact mul_pos (by exact_mod_cast weightD_pos i) hr
  rw [nonroot_mass_eq,←OpsVariance.nonroot_mass]
  exact hw.trans_le (single_le_sum (f := fun k => midCoeff (pieceWeights i) r k)
    (fun k _ => midCoeff_nonneg _ hr.le k) hj)

def MiddleSupport {L : ℕ} (E : Finset (ScaleAtom L)) : Prop :=
  ∀ a ∈ E, ∃ b : Blk,∃ i : Fin 33,a = .inl (.inr b) ∧ blockSite b=.inl i

noncomputable def middleFactor (w : Target.Weil) (L : ℕ) (takeRoot : Bool) :
    (a : ScaleAtom L) → TheoremCBlock.AtomMeasure paperM0 blocks paperTail L a
  | .inl (.inr b) => match blockSite b with
    | .inl i => if takeRoot then oldRootMeasure i (blockNonempty w b) else nonrootMeasure i (blockNonempty w b)
    | .inr _ => 0
  | .inl (.inl _) | .inr _ => 0

private theorem middleFactor_unit (w : Target.Weil) (L : ℕ) {E : Finset (ScaleAtom L)}
    (hm : MiddleSupport E) (a : ScaleAtom L) (ha : a ∈ E) :
    let R := middleFactor w L true a
    let M := middleFactor w L false a
    0 < mass M ∧ UnitInsertion R ∧ UnitInsertion ((mass M)⁻¹ • M) := by
  obtain ⟨b,i,rfl,hs⟩ := hm a ha
  simp only [middleFactor,hs,ite_true,Bool.false_eq_true,ite_false]
  let hn := blockNonempty w b
  have hpos := physical_nonroot_mass_pos i hn
  refine ⟨hpos,UnitInsertion.of_law _ (physical_root_uniform (primes b) hn (root i)) ?_,unitScale _
    (physical_nonroot_positive i hn ((root i).law _ hn) (div_nonneg zero_le_one (Real.sqrt_nonneg _))) hpos
    (physical_nonroot_moment b i hs hn ((root i).law _ hn))⟩
  exact (physical_root_moment (primes b) hn (fun j => (by decide : 64 ≤ Q3).trans (blockPrimes_mod_ge b j).2)
    (root i)).mono_exponent zero_le_one (by norm_num) (by norm_num [params])

private theorem nonroot_nonneg (w : Target.Weil) (L : ℕ) (a : ScaleAtom L) : 0 ≤ mass (middleFactor w L false a) := by
  rcases a with (q | b) | j
  · exact le_rfl
  · cases hs : blockSite b with
    | inl i => simpa only [middleFactor,hs,Bool.false_eq_true,ite_false] using (physical_nonroot_mass_pos i (blockNonempty w b)).le
    | inr k => simp only [middleFactor,hs]; exact le_rfl
  · exact le_rfl

private theorem extract_product {J : Type} [Fintype J] [DecidableEq J] {X : J → Type}
    [∀ j,Fintype (X j)] [∀ j,DecidableEq (X j)] (O R N : ∀ j,SlotMeasure (X j)) (E : Finset J)
    (h : J → ℝ) (hh : ∀ j,0 ≤ h j) (F : (∀ j,X j) → ℝ)
    (hsplit : ∀ j ∈ E,O j = (1+h j)⁻¹ • (R j + h j • N j)) {P : ℝ}
    (hB : ∀ f : J → Bool,(∃ j,f j=true) → (∀ j,f j=true → j ∈ E) →
      diagonalIntegral (tensorLaw (fun j => if f j then N j else onBlocks E R O j)) F ≤ P) :
    (∏ j ∈ E,(1+h j))*diagonalIntegral (tensorLaw O) F - ((∏ j ∈ E,(1+h j))-1)*P ≤
      diagonalIntegral (tensorLaw (onBlocks E R O)) F := by
  have hmer := energy_merge_le O R N E h hh F hB
  have he : onBlocks E (fun j => R j + h j • N j) O =
      fun j => (if j ∈ E then 1+h j else 1) • O j := by
    funext j
    by_cases hj : j ∈ E
    · simp only [onBlocks,hj,ite_true]
      rw [hsplit j hj,smul_smul,mul_inv_cancel₀ (show 1+h j ≠ 0 by linarith [hh j]),one_smul]
    · simp [onBlocks,hj]
  rw [he,tensorLaw_smul] at hmer
  have hpr : (∏ j,if j∈E then 1+h j else 1) = ∏ j∈E,(1+h j) := by
    rw [←prod_filter]
    simp
  rw [hpr] at hmer
  change (∏ j∈E,(1+h j))*diagonalIntegral (tensorLaw O) F -
    diagonalIntegral (tensorLaw (onBlocks E R O)) F ≤ _ at hmer
  linarith

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A) {G : Refinement (U.toPrefix (hMR := hMR) (hFour := hFour) prices).toFamily}
  {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (I := (U.toPrefix (hMR := hMR) (hFour := hFour) prices).toFamily)
    (prefixOnly (I := U.toPrefix (hMR := hMR) (hFour := hFour) prices) G) d)

/-- Simultaneous squared-step production for unit records on a fixed-prefix support. -/
theorem physical_prefix_units :
    ∃ c : ℝ,0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y (fun L B =>
      ∀ (E : Finset (ScaleAtom L)) (K : ∀ b,TheoremCBlock.AtomMeasure paperM0 blocks paperTail L b),
      E.Nonempty → (∀ j : PaperJt L,Sum.inr j ∉ E) → (∀ a ∈ E,UnitInsertion (K a)) →
      (∀ a ∉ E,K a=(productionData H).R.law paperTail L a) →
      diagonalIntegral (tensorLaw K) (Fₗ L B) ≤
        (1+scaleU blockScale M₀ Qc stageTau L)*(∏ a ∈ E,selectionFactor decay paperTail (productionData H).S.selPre L a)*
        (productionData H).Y L B+c*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B) := by
  obtain ⟨c,hc,ht⟩ := physical_plain_small H
  refine ⟨c,hc,?_⟩
  filter_upwards [ht,physicalPrefix_small U H] with L hL hmax
  intro C hC hi B hB hY E K hE hpre hK hoff
  have h := hL C hC hi B hB hY E K hE (fun a ha => (hK a ha).positive) (fun a ha => (hK a ha).moment) hoff (hmax E hpre)
  have hvar : selectionVariation L E K = 1 := by
    apply prod_eq_one
    intro a _
    exact (sum_abs_lawDensity_eq_mass _ (hK a.val a.property).positive.1).trans (hK a.val a.property).mass_one
  rw [hvar,one_mul] at h
  have ha : 0 ≤ decay := by norm_num [decay]
  have hfactor := hselF_of_parity (productionData H) (prefix_pairwise (paper_pairwise L))
    (parity_blockPaperStandingAt _ decay ha recordIndex) (hsel_blockPaperStandingAt _ decay ha recordIndex) L
  have hstep : ((stepR (mods L) E 1:ℕ):ℝ)^decay ≤ ∏ a∈E,selectionFactor decay paperTail (productionData H).S.selPre L a := by
    rw [stepR_rpow_eq_prod_coprime _ (crtModuli_pairwise blocks (paper_pairwise L))]
    exact prod_le_prod₀ (fun a _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) (fun a _ => hfactor a)
  have hz := scaleU_nonneg blockScale M₀ Qc stageTau L
  have hmain := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hstep (by linarith only [hz] :
    0 ≤ 1+scaleU blockScale M₀ Qc stageTau L)) (Param.counterexample_pos params hC hY).le
  exact ((le_abs_self _).trans h).trans (add_le_add hmain le_rfl)

/-- Root extraction for every nonempty selected set of physical middle atoms.
The total error is multiplied by the exact excess mass of the full expansion. -/
theorem physical_root_carries_product :
    ∃ c : ℝ,0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y (fun L B =>
      ∀ E : Finset (ScaleAtom L),E.Nonempty → MiddleSupport E →
      let S := ∏ a ∈ E,(1+mass (middleFactor hW L false a))
      let CX := ∏ a ∈ E,selectionFactor decay paperTail (productionData H).S.selPre L a
      S*(productionData H).Y L B - (S-1)*((1+scaleU blockScale M₀ Qc stageTau L)*CX*(productionData H).Y L B+
        c*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B) ≤
        diagonalIntegral (tensorLaw (onBlocks E (middleFactor hW L true) ((productionData H).R.law paperTail L))) (Fₗ L B)) := by
  obtain ⟨c,hc,ht⟩ := physical_prefix_units U H
  refine ⟨c,hc,?_⟩
  filter_upwards [ht] with L hL
  intro C hC hi B hB hY E hE hm S CX
  let O := (productionData H).R.law paperTail L
  let R := middleFactor hW L true
  let M := middleFactor hW L false
  let h (a) := mass (M a)
  let N (a) := (h a)⁻¹ • M a
  have hunit (a) (ha : a ∈ E) := middleFactor_unit hW L hm a ha
  have hsplit (a) (ha : a ∈ E) : O a = (1+h a)⁻¹ • (R a+h a • N a) := by
    have he : h a • N a = M a := by
      rw [show N a = (h a)⁻¹ • M a from rfl,smul_smul,mul_inv_cancel₀ (hunit a ha).1.ne',one_smul]
    rw [he]
    obtain ⟨b,i,rfl,hs⟩ := hm a ha
    simpa only [h,R,M,middleFactor,hs,ite_true,Bool.false_eq_true,ite_false] using physical_reference_split U H L b i hs
  have hpre (j : PaperJt L) : Sum.inr j ∉ E := by
    intro hj
    obtain ⟨b,i,e,_⟩ := hm _ hj
    cases e
  conv_lhs => enter [1,2]; rw [Y_eq_diag (D := productionData H) L B]
  apply extract_product O R N E h (nonroot_nonneg hW L) (Fₗ L B) hsplit
  intro f _ hin
  apply hL C hC hi B hB hY E _ hE hpre
  · intro a ha
    by_cases hf : f a = true
    · rw [ite_eq_left hf]; exact (hunit a ha).2.2
    · rw [ite_eq_right hf,onBlocks,ite_eq_left ha]; exact (hunit a ha).2.1
  · intro a ha
    rw [ite_eq_right (fun hf => ha (hin a hf)),onBlocks,ite_eq_right ha]

end ChosenMiddle
end Sarkozy.RecordInduction.Selected.Repair
