module

public import Supplement.PhysicalSelectedFoldComponents

/-! The multi-prime comparison bounds at the recorded prices using the
proved component ceiling. Only the symmetric and skew one-prime forms remain. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle
open Sarkozy.TheoremC Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.PartVRecords Sarkozy.MiddleRecords
  Sarkozy.CancellationSteps Sarkozy.BlockSpecPaper Sarkozy.FirstStagePaper Sarkozy.MiddleComparison
  Sarkozy.SignedComponents Sarkozy.SignedGram Sarkozy.SignedDecomp Sarkozy.NormBoundsPaper4
  Sarkozy.MainFinal Sarkozy.CompSharp Sarkozy.PrimeGram

set_option maxHeartbeats 0 in
theorem componentReserve : ∀ i : Fin 33,
    (gamX i+eo73 i*rX i)^2 + 627/500*(19/10)^2 ≤ value (rows i).foldSym ∧
    627/500*(19/10)^2 ≤ value (rows i).foldRem ∧ 19/10*rX i ≤ 1 := by decide +kernel

def SignedComparisonPrimeForms (w : Target.Weil) : Prop :=
  ∀ b i, blockSite b = .inl i → ∀ (hne : MiddleNonempty (primes b)) j,
    SymPrime (primes b) hne (foldComponents w hne) MainFinal2.tPaper ((prices i).sF*rP (primes b) j^2) j ∧
    SkewPrime (primes b) hne (foldComponents w hne) MainFinal2.tPaper
      ((prices i).ℓ*rP (primes b) j+(prices i).aF*rP (primes b) j^2) j

private theorem sizes_of_forms (w : Target.Weil) (hforms : SignedComparisonPrimeForms w)
    {b : Blk} {i : Fin 33} (hs : blockSite b = .inl i) (hne : MiddleNonempty (primes b))
    (root : FiniteLaw (ZMod 6 × Fin 2 → BlockLabel (primes b))) (W : MiddleWeights) (I : MiddleInputs)
    {r : ℝ} (hr : 0 ≤ r) (hrb : r = 1/Real.sqrt (blockLeast b:ℝ)) :
    let κ := prices i
    let R := ofFoldM (primes b) (classThree_blockPrimes b) hne root W I hr (firstInputs.bmin b)
      (foldComponents w hne) MainFinal2.tPaper MainFinal2.tPaper_nonneg MainFinal2.tPaper_le_one
      (firstInputs.bmin b) κ.sF κ.aF κ.ℓ κ.sE κ.aE
    FoldSizes R.N r κ := by
  intro κ R
  let h := classThree_blockPrimes (blockOf := blockMap) b
  have hX : (XQ i:ℝ) ≤ blockLeast b := by
    obtain ⟨j,hj⟩ := blockLeast_mem b
    rw [← hj]
    exact_mod_cast (blockPrimes_mem_piece hs j).1
  have hbp (j) : (blockLeast b:ℝ) ≤ (primes b j:ℝ) := by exact_mod_cast blockLeast_le b j
  have hF : FoldInputsC (primes b) hne (foldComponents w hne) κ.sF κ.aF κ.ℓ (19/10) 0 :=
    ⟨fun j => (hforms b i hs hne j).1, fun j => (hforms b i hs hne j).2,
     fun c j => by simpa only [zero_mul,add_zero] using selected_component w hne c j⟩
  obtain ⟨hS,hA,hc⟩ := componentReserve i
  have hSc := (Rat.cast_le (K := ℝ)).mpr hS
  have hAc := (Rat.cast_le (K := ℝ)).mpr hA
  have hCc := (Rat.cast_le (K := ℝ)).mpr hc
  push_cast at hSc hAc hCc
  have hNorm := fold_paper_gen (primes b) h hne root W I hr (firstInputs.bmin b) (foldComponents w hne)
    (reflected_components w hne) i (b' := (blockLeast b:ℝ)) (cB := 19/10) (R := 0)
    (by norm_num) (by norm_num) hX hbp
    (show 0 ≤ (prices i).ℓ from (show 0 ≤ (value (rows i).foldLead:ℝ) by unfold value; positivity))
    (by simp only [Rat.cast_pow,Rat.cast_add,Rat.cast_mul,zero_mul,add_zero]; exact hSc)
    (by simp only [zero_mul,add_zero]; exact hAc)
    (by simpa only [zero_mul,add_zero] using hCc) hF
  constructor
  · intro k
    conv_rhs => rw [hrb]
    exact max_le (ofFold_N_le _ h hne root W I hr (firstInputs.bmin b) (foldComponents w hne)
      MainFinal2.tPaper_nonneg MainFinal2.tPaper_le_one (hNorm.Fs k)) le_rfl
  · intro k
    conv_rhs => rw [hrb]
    exact max_le (ofFold_N_le _ h hne root W I hr (firstInputs.bmin b) (foldComponents w hne)
      MainFinal2.tPaper_nonneg MainFinal2.tPaper_le_one (hNorm.Fa k)) le_rfl

theorem comparisonFolds_of_forms (w : Target.Weil) (A : LocalInputs) (h : SignedComparisonPrimeForms w) :
    ComparisonFoldBounds w A := by
  intro b i hs
  have aux (S : PaperBlockSpec blockMap b) (sh : ShapeAt i S) (hu : ComparisonLawPaper.specUpper S = false) :
      let κ := prices i
      foldAtData w κ S (FoldSpec.toSpecDataM w firstInputs MainFinal2.tPaper_nonneg MainFinal2.tPaper_le_one
        (firstInputs.bmin b) κ.sF κ.aF κ.ℓ κ.sE κ.aE S (selectedMiddleFolds w S hu)) := by
    cases S with
    | upper _ => exact False.elim sh
    | middleUniform M | middleIndividual M | middleCoherent M =>
      exact sizes_of_forms w h hs M.hne _ M.W M.I M.hr (sh.2.2.trans (blockScale_eq_inv_sqrt b))
  exact aux _ (selected_shape A w b i hs) (middleSite_notUpper (hW := w) (A := A) b i hs)

end Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle
