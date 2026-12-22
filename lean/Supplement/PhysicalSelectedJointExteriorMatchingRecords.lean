module

public import Supplement.PhysicalSelectedJointExteriorCredit
public import Supplement.PhysicalSelectedJointSingletonSite
public import Supplement.PhysicalSelectedJointFilledMatching

/-! The reserved Gram increment at an exterior middle block contains either
actual matching half diagonal at the coefficient of the two E-add records. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle

open Finset Function Sarkozy.TheoremC Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor
  Sarkozy.MainAnchor Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.PartV Sarkozy.PaperFrame Sarkozy.DensityFibre
  Sarkozy.BlockSpecPaper Sarkozy.RecordInduction.BlockClosing Sarkozy.FourierArithmetic Sarkozy.Structured
  Sarkozy.Comparison Sarkozy.RecordExpansion Sarkozy.RecordExpansion.Choice Sarkozy.OpsVariance Sarkozy.Variance
  Sarkozy.Functional Sarkozy.DensityChain2 Sarkozy.DensityChain Sarkozy.IndexSupport Sarkozy.FirstStagePaper
  Sarkozy.MiddleRecords Sarkozy.EnvelopeInputs Sarkozy.EnvelopeEnergiesPaper Sarkozy.DensityUpgrade
  Sarkozy.TheoremCBlock Sarkozy.PartVRecords Sarkozy.EnvelopeSteps Sarkozy.ClassInputsPaper
  Sarkozy.Labellings Sarkozy.MiddleRefinement Sarkozy.MiddleComparison Sarkozy.SignedEstimates Sarkozy.SignedDecomp

set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 1024
set_option maxRecDepth 8192
set_option linter.constructorNameAsVariable false

local notation "blocks" => paperAtomMap blockMap

/-- Each block matching record has the same physical two-layer graph law in
all root regimes. Only middle sites are used. -/
noncomputable def exteriorMatchingWeight (w : Target.Weil) (L : ℕ) (j : Fin 2) :
    (a : ScaleAtom L) → (Slot → BlockFrame.BlockLabel paperM0 blocks paperTail L a) → ℝ
  | .inl (.inr b) => oldMatchingRow w b j
  | _ => 0

noncomputable def exteriorHalf (w : Target.Weil) (L : ℕ) (j : Fin 2) (a : ScaleAtom L) :=
  plusMarginal reservedCut (exteriorMatchingWeight w L j a)

/-- Each matching diagonal appears with its own half of the E-add mass. -/
noncomputable def matchingGramCoef (w : Target.Weil) (L : ℕ) : ScaleAtom L → ℝ
  | .inl (.inr b) => match blockSite b with
    | .inl i => let D := jointFrame b i (blockNonempty w b)
                D.P⁻¹*(D.W.v .D*D.r^2)
    | .inr _ => 0
  | _ => 0

noncomputable def matchingSiteCap (L : ℕ) : ScaleAtom L → ℝ
  | .inl (.inr b) => 3/((blockLeast b:ℝ)-3)
  | _ => 0

theorem matchingGramCoef_nonneg (w : Target.Weil) (L : ℕ) (a : ScaleAtom L) : 0 ≤ matchingGramCoef w L a := by
  rcases a with (q|b)|j
  · exact le_rfl
  · cases hs : blockSite b with
    | inl i =>
        let D := jointFrame b i (blockNonempty w b)
        simpa only [matchingGramCoef,hs] using mul_nonneg (inv_nonneg.mpr D.P_pos.le) (D.coef2_nonneg .D)
    | inr i => simp [matchingGramCoef,hs]
  · exact le_rfl

theorem exteriorMatchingWeight_eq (w : Target.Weil) (L : ℕ) {E : Finset (ScaleAtom L)} (hm : MiddleSupport E)
    {a : ScaleAtom L} (ha : a∈E) (j : Fin 2) :
    signedIntegral (exteriorMatchingWeight w L j a)=middleProductMatching w L j false a := by
  obtain ⟨b,i,rfl,hs⟩ := hm a ha
  simp only [exteriorMatchingWeight,middleProductMatching,hs,Bool.false_eq_true,ite_false]
  rfl

/-- Both half marginals, transpose symmetry, the mass and centered norm for
the emitted matching at every exterior site. -/
theorem exteriorMatching_inputs (w : Target.Weil) (L : ℕ) {E : Finset (ScaleAtom L)} (hm : MiddleSupport E)
    {a : ScaleAtom L} (ha : a∈E) (j : Fin 2) :
    let W := exteriorMatchingWeight w L j a
    let m := exteriorHalf w L j a
    (∀ z,0 ≤ W z) ∧ minusMarginal reservedCut W=m ∧
      (∀ f g,reservedCut.form (signedIntegral W) f g=reservedCut.form (signedIntegral W) g f) ∧
      (∑ z,m z)=1 ∧ CentredNormLe reservedCut (signedIntegral W) m (matchingSiteCap L a) := by
  obtain ⟨b,i,rfl,_⟩ := hm a ha
  let hn := blockNonempty w b
  let ρ := (root i).law _ hn
  let M := blockMatch (primes b) hn ρ j
  have h7 : 7 ≤ blockLeast b := (by decide : 7≤2^24).trans (two_pow_24_le_blockLeast b)
  exact ⟨M.nonneg,blockMatch_minus _ hn ρ j,blockMatch_symm _ hn ρ j,
    sum_plusMarginal_emit _ _,centredNormLe_blockMatch _ hn ρ j (blockLeast b) h7 (blockLeast_le b)⟩

theorem exteriorHalf_unit (w : Target.Weil) (L : ℕ) {E : Finset (ScaleAtom L)} (hm : MiddleSupport E)
    {a : ScaleAtom L} (ha : a∈E) (j : Fin 2) : UnitInsertion (reservedCut.diagonalLaw (exteriorHalf w L j a)) := by
  obtain ⟨b,i,rfl,hs⟩ := hm a ha
  let hn := blockNonempty w b
  let ρ := (root i).law _ hn
  let D := jointFrame b i hn
  have e : reservedCut.diagonalLaw (exteriorHalf w L j (.inl (.inr b)))=D.diag .S j := matchingSide_eq_diag b i hn j
  rw [e]
  let k : MidIdx := (false,⟨.S,j⟩)
  have hk : k ≠ OpsVariance.rootIdx := by intro eq;exact Bool.noConfusion (congrArg Prod.fst eq)
  have hp (v) : 64 ≤ primes b v := (by decide : 64≤2^24).trans ((table_check i).1.trans (blockPrimes_mem_piece hs v).1)
  exact UnitInsertion.of_law (midComponent (middleBlockFieldLaws (primes b) hn ρ) k)
    (nonroot_uniform _ hn ρ k hk) ((nonroot_good_moment _ hp hn ρ k hk rfl).mono_exponent zero_le_one (by norm_num) (by norm_num [params]))

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A) {G : Refinement (U.toPrefix (hMR := hMR) (hFour := hFour) prices).toFamily}
  {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (I := (U.toPrefix (hMR := hMR) (hFour := hFour) prices).toFamily)
    (prefixOnly (I := U.toPrefix (hMR := hMR) (hFour := hFour) prices) G) d)

/-- The complete Gram background dominates the chosen matching diagonal at
its actual E-add weight, simultaneously for either orientation. -/
theorem physical_matching_gram_background (L : ℕ) {E : Finset (ScaleAtom L)} (hm : MiddleSupport E)
    {a : ScaleAtom L} (ha : a∈E) (j : Fin 2) :
    reservedCut.Below (matchingGramCoef hW L a • reservedCut.diagonalLaw (exteriorHalf hW L j a))
      (∑ t,(productionData H).GB.κu L a t) := by
  obtain ⟨b,i,rfl,hs⟩ := hm a ha
  let hn := blockNonempty hW b
  let D := jointFrame b i hn
  have hfh : 0 ≤ D.I.f₁+D.I.h₁ := add_nonneg (pieceInputs_nonneg i).2.2.1 (pieceInputs_nonneg i).2.2.2.2.1
  have hb : 3<D.b := by
    change 3<(blockLeast b:ℝ)
    exact_mod_cast (show 3<blockLeast b by have := two_pow_24_le_blockLeast b;omega)
  have hpos := D.records_reserved_positive hfh hb
  have hGH := hpos.2.2.2.1.add hpos.2.2.2.2.1
  have hp : 0 ≤ D.P⁻¹ := inv_nonneg.mpr D.P_pos.le
  have hdiag : reservedCut.diagonalLaw (exteriorHalf hW L j (.inl (.inr b)))=D.diag .S j := matchingSide_eq_diag b i hn j
  have hgram := physical_middle_gram_increment U H L b i hs
  rw [Sarkozy.OpsVariance.N₀_eq,add_sub_cancel_left] at hgram
  rw [hgram,hdiag]
  simp only [matchingGramCoef,hs]
  change reservedCut.Positive (D.P⁻¹ • (D.Eadd+D.Gpol+D.Hdiag) - (D.P⁻¹*(D.W.v .D*D.r^2)) • D.diag .S j)
  let A₀ := D.diag .S (0:Fin 2)
  let A₁ := D.diag .S (1:Fin 2)
  let v := D.W.v .D*D.r^2
  have hv : 0 ≤ v := D.coef2_nonneg .D
  have h₀ : reservedCut.Positive (A₀) := D.diag_positive .S 0
  have h₁ : reservedCut.Positive (A₁) := D.diag_positive .S 1
  have gram {X : Type} [AddCommGroup X] [Module ℝ X] (r v : ℝ) (x y g h : X) :
      r • (v • (x+y)+g+h) - (r*v) • x = r • (v • y+(g+h)) := by module
  fin_cases j
  · change reservedCut.Positive (D.P⁻¹ • (v • (A₀+A₁)+D.Gpol+D.Hdiag) - (D.P⁻¹*v) • A₀)
    rw [gram]
    exact ((h₁.smul hv).add hGH).smul hp
  · change reservedCut.Positive (D.P⁻¹ • (v • (A₀+A₁)+D.Gpol+D.Hdiag) - (D.P⁻¹*v) • A₁)
    rw [add_comm A₀ A₁,gram]
    exact ((h₀.smul hv).add hGH).smul hp

end Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle
