module

public import Supplement.PhysicalSelectedJointMeanOrientations

/-! The raw CP4 skew envelope at a selected middle atom contains both
fold orientations and both matching orientations, each at the unrounded
normalised square-scale matching resource. -/
@[expose] public section

namespace Sarkozy.RecordInduction.Selected.Repair

open Finset Function Sarkozy.TheoremC Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor
  Sarkozy.MainAnchor Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.PartV Sarkozy.BlockSpecPaper
  Sarkozy.RecordInduction.BlockClosing Sarkozy.RecordInduction.Production Sarkozy.Structured Sarkozy.Comparison
  Sarkozy.RecordExpansion Sarkozy.RecordExpansion.Choice Sarkozy.OpsVariance Sarkozy.Variance
  Sarkozy.FirstStagePaper Sarkozy.TheoremCBlock Sarkozy.PartVRecords Sarkozy.Labellings Sarkozy.MiddleRecords
  Sarkozy.SignedComponents Sarkozy.MiddleComparison Sarkozy.MiddleRefinement Sarkozy.ComparisonLawPaper
  Sarkozy.SignedEstimates ChosenMiddle

set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 1024
set_option maxRecDepth 8192

private def nativeShare (α : ℝ) : Chg ⊕ Del → ℝ
  | .inl (.inl _) | .inl (.inr (.inl _)) => α
  | _ => 0

private theorem four_tags_below {X : Type} [Fintype X] [DecidableEq X]
    (p : Chg ⊕ Del → ℝ) (K : Chg ⊕ Del → SlotMeasure X) (α : ℝ)
    (hK : ∀ t, reservedCut.Positive (K t)) (hp : ∀ t, 0 ≤ p t)
    (hf : ∀ j, α ≤ p (.inl (.inl j))) (hm : ∀ j, α ≤ p (.inl (.inr (.inl j)))) :
    reservedCut.Below (α • ((∑ j, K (.inl (.inl j))) + ∑ j,K (.inl (.inr (.inl j)))))
      (∑ t, p t • K t) := by
  classical
  have hq (t) : nativeShare α t ≤ p t := by
    rcases t with (j|j|z)|d
    · exact hf j
    · exact hm j
    · exact hp _
    · exact hp _
  have he : (∑ t,nativeShare α t • K t) =
      α • ((∑ j, K (.inl (.inl j))) + ∑ j,K (.inl (.inr (.inl j)))) := by
    simp only [Fintype.sum_sum_type, nativeShare, zero_smul, sum_const_zero, add_zero,
      smul_add, Finset.smul_sum]
  change reservedCut.Positive (_ - _)
  rw [←he,←sum_sub_distrib]
  apply ReflectionCut.Positive.sum
  intro t _
  convert (hK t).smul (sub_nonneg.mpr (hq t)) using 1
  module

set_option maxRecDepth 10000 in
private theorem fold_skew_gates : ∀ i : Fin 33, 1 ≤ value (ChosenMiddle.rows i).foldLead ∧
    0 ≤ value (ChosenMiddle.rows i).foldRem := by decide +kernel

private theorem frame_skew_arms {b : Blk} (w : Target.Weil) (i : Fin 33)
    (hne : MiddleNonempty (primes b))
    (ρ : FiniteLaw (ZMod 6 × Fin 2 → PartV.BlockLabel (primes b))) (W : MiddleWeights)
    (I : MiddleInputs) {r : ℝ} (hr : 0 ≤ r) (hw : W = pieceWeights i) (hI : I = pieceInputs i)
    (hr' : r = 1/√(blockLeast b:ℝ)) :
    let D := middleFrame (primes b) hne ρ W I hr (firstInputs.bmin b) (classThree_blockPrimes b)
    let κ := prices i
    let R := (ofFoldM (primes b) (classThree_blockPrimes b) hne ρ W I hr (firstInputs.bmin b)
      (physicalFolds w b) MainFinal2.tPaper MainFinal2.tPaper_nonneg MainFinal2.tPaper_le_one (firstInputs.bmin b)
      κ.sF κ.aF κ.ℓ κ.sE κ.aE).toReplacements
    (∀ t, reservedCut.Positive (envT D t)) →
    reservedCut.Below ((matchingResources b i hne).1 •
      ((∑ j,env (jointFrame b i hne).F (true,⟨.D,foldPat j⟩)) + ∑ j,env (jointFrame b i hne).F (true,⟨.S,j⟩)))
      (∑ t,R.piT t .skew • envT D t) := by
  subst W I r
  intro D κ R hK
  let r := 1/√(blockLeast b:ℝ)
  let α := D.P⁻¹*(D.W.w .D*r^2)
  have hscale : 0 ≤ D.P⁻¹*(D.W.w .D*r) :=
    mul_nonneg (inv_nonneg.mpr D.P_pos.le) (mul_nonneg (D.W.w_nonneg _) hr)
  have ha : 1 ≤ κ.aE := by
    have h := (Rat.cast_le (K:=ℝ)).mpr (pieceResourceGates i).2.2.2.2.2
    push_cast at h
    exact h
  have hl : 1 ≤ κ.ℓ := by
    have h := (Rat.cast_le (K:=ℝ)).mpr (fold_skew_gates i).1
    push_cast at h
    exact h
  have hf : 0 ≤ κ.aF := by
    have h := (Rat.cast_le (K:=ℝ)).mpr (fold_skew_gates i).2
    push_cast at h
    exact h
  have hF (j : Fin 2) : α ≤ R.piT (.inl (.inl j)) .skew := by
    have hN : κ.ℓ*r + κ.aF*r^2 ≤ R.N (.inl j) .skew := le_max_right _ _
    have hnr : r ≤ R.N (.inl j) .skew := (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hl (show 0≤r from hr) : r ≤ κ.ℓ*r).trans
        ((le_add_of_nonneg_right (mul_nonneg hf (sq_nonneg r))).trans hN)
    change D.P⁻¹*(D.W.w .D*r^2) ≤ D.P⁻¹*(D.W.w .D*r^1)*R.N (.inl j) .skew
    rw [pow_one,show D.P⁻¹*(D.W.w .D*r^2) = D.P⁻¹*(D.W.w .D*r)*r by ring]
    exact mul_le_mul_of_nonneg_left hnr hscale
  have hM (j : Fin 2) : α ≤ R.piT (.inl (.inr (.inl j))) .skew := by
    have hN : κ.aE*r ≤ R.N (.inr (.inl j)) .skew := le_max_right _ _
    have hnr : r ≤ R.N (.inr (.inl j)) .skew := (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right ha (show 0≤r from hr) : r ≤ κ.aE*r).trans hN
    change D.P⁻¹*(D.W.w .D*r^2) ≤ D.P⁻¹*(D.W.w .S*r^1)*R.N (.inr (.inl j)) .skew
    rw [pow_one,show D.W.w .S = D.W.w .D by rfl,
      show D.P⁻¹*(D.W.w .D*r^2) = D.P⁻¹*(D.W.w .D*r)*r by ring]
    exact mul_le_mul_of_nonneg_left hnr hscale
  exact four_tags_below (fun t=>R.piT t .skew) (envT D) α hK (fun t=>R.piT_nonneg t .skew) hF hM

private theorem spec_skew_arms {b : Blk} (w : Target.Weil) (i : Fin 33)
    (S : PaperBlockSpec blockMap b) (sh : ShapeAt i S) (hu : specUpper S=false) :
    let hn := blockNonempty w b
    let κ := prices i
    let D := jointFrame b i hn
    let sd := FoldSpec.toSpecDataM w firstInputs MainFinal2.tPaper_nonneg MainFinal2.tPaper_le_one
      (firstInputs.bmin b) κ.sF κ.aF κ.ℓ κ.sE κ.aE S (selectedMiddleFolds w S hu)
    let A := atomOf w firstInputs S sd
    reservedCut.Below ((matchingResources b i hn).1 •
      ((∑ j,env D.F (true,⟨.D,foldPat j⟩)) + ∑ j,env D.F (true,⟨.S,j⟩)))
      (∑ t,A.πt t .skew • A.D t .skew) := by
  cases S with
  | upper _ => contradiction
  | middleUniform M | middleIndividual M | middleCoherent M =>
    obtain ⟨hw,hI,hr⟩ := sh
    intro hn κ D sd A
    exact frame_skew_arms w i M.hne _ M.W M.I M.hr hw hI
      (hr.trans (MainFinal.blockScale_eq_inv_sqrt b))
      (fun t => EnvelopesPaper.positive_of_nonneg_diagonal (A.D_prob t .skew).1 (A.D_diag t .skew))

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A)
local notation "I₀" => U.toPrefix (hMR:=hMR) (hFour:=hFour) prices

/-- The whole physical CP4 skew sum funds all four reserved diagonals
simultaneously on the actual prefix atom. -/
theorem physical_middle_skew_arms {G : Refinement (I₀).toFamily}
    {d : LedgerInputs.Channel → ℝ}
    (H : ComplementBounds (I:=(I₀).toFamily) (prefixOnly (I:=I₀) G) d)
    (L : ℕ) (b : Blk) (i : Fin 33) (hs : blockSite b=.inl i) :
    let a : ScaleAtom L := .inl (.inr b)
    reservedCut.Below ((meanMatchingResources hW L a).1 •
      ((∑ j,meanNativeDiagonal hW L true j a) + ∑ j,meanNativeDiagonal hW L false j a))
      (∑ t,(productionData H).CL.πt L a t .skew • (productionData H).CL.D L a t .skew) := by
  classical
  intro a
  let D := jointFrame b i (blockNonempty hW b)
  let z := (matchingResources b i (blockNonempty hW b)).1 •
    ((∑ j,env D.F (true,⟨.D,foldPat j⟩)) + ∑ j,env D.F (true,⟨.S,j⟩))
  have hpre : let site := (I₀).toFamily.pre (.inr b)
      reservedCut.Below z (∑ t,site.πt t .skew • site.D t .skew) := by
    dsimp only
    rw [U.pre_middle prices b i hs]
    exact spec_skew_arms hW i (spec A hW b) (selected_shape A hW b i hs) (middleSite_notUpper b i hs)
  simp only [a,meanMatchingResources,meanNativeDiagonal,hs,Bool.false_eq_true,ite_false,ite_true]
  change reservedCut.Below z (∑ t,((I₀).toFamily.pre (.inr b)).πt t .skew • ((I₀).toFamily.pre (.inr b)).D t .skew)
  exact hpre

end Sarkozy.RecordInduction.Selected.Repair
