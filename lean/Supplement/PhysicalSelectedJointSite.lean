module

public import Supplement.PhysicalSelectedJointOutside

/-! All three resources in the displayed joint resource inequalities of
§24a, evaluated on the actual frame and the selected matching side records. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle

open Finset Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.Labellings Sarkozy.PartVRecords
  Sarkozy.MiddleRecords Sarkozy.MiddleComparison Sarkozy.SignedComponents Sarkozy.ClassData
  Sarkozy.BlockSpecPaper Sarkozy.CancellationSteps Sarkozy.MainAnchor Sarkozy.FirstStagePaper
  Sarkozy.PaperNumbers Sarkozy.MiddleRefinement Sarkozy.RecordInduction.Production Sarkozy.TheoremC

private theorem diagonal_expect {X : Type} [Fintype X] [DecidableEq X] (D : FrameData X)
    (t : PType) (j : t.Pat) (f : (Slot → X) → ℝ) :
    D.diag t j f = (middleDiagonal D.F (false,⟨t,j⟩)).expect f := by
  rw [FiniteLaw.expect_eq_signedIntegral]
  rfl

theorem jointSiteResources {b : Blk} {i : Fin 33} (hs : blockSite b = .inl i)
    (hne : MiddleNonempty (primes b)) (C : FoldComponents (primes b) hne)
    (f : (Slot → BlockLabel (primes b)) → ℝ) (hf : ∀ x, 0 ≤ f x) :
    let r := 1/√(blockLeast b:ℝ)
    let κ := prices i
    let M := (root i).law (primes b) hne
    let D := middleFrame (primes b) hne M (pieceWeights i) (pieceInputs i)
      (by positivity : 0 ≤ r) (firstInputs.bmin b) (classThree_blockPrimes b)
    let R := (ofFoldM (primes b) (classThree_blockPrimes b) hne M (pieceWeights i) (pieceInputs i)
      (by positivity : 0 ≤ r) (firstInputs.bmin b) C MainFinal2.tPaper MainFinal2.tPaper_nonneg
      MainFinal2.tPaper_le_one (firstInputs.bmin b) κ.sF κ.aF κ.ℓ κ.sE κ.aE).toReplacements
    let α := (matchingResources b i hne).1
    let β := (matchingResources b i hne).2
    let δE := ∑ j : Fin 2,(middleDiagonal D.F (false,⟨.S,j⟩)).expect f
    let δF := ∑ j : Fin 2,(middleDiagonal D.F (true,⟨.D,foldPat j⟩)).expect f
    let k := sideCoefL D R (side i) (side i)
    D.P⁻¹*(D.Eadd + D.Hdiag) f = β*δE ∧
    α*δE ≤ ∑ j : Fin 2,k (.inr j)*sideRec D (.inr j) f ∧
    (sigmaQ:ℝ)*α*δF ≤ ∑ j : Fin 2,k (.inl j)*sideRec D (.inl j) f ∧
    k = sideCoefR D R (side i) (side i) := by
  intro r κ M D R α β δE δF k
  have hj (j : Fin 2) : D.diag .S j f = (middleDiagonal D.F (false,⟨.S,j⟩)).expect f := diagonal_expect D _ _ _
  constructor
  · change D.P⁻¹*(D.W.v .D*r^2*(D.diag .S 0 f+D.diag .S 1 f) +
      D.hCoef*(D.diag .S 0 f+D.diag .S 1 f)) =
      (D.P⁻¹*(D.W.v .D*r^2+D.hCoef))*(∑ j : Fin 2,(middleDiagonal D.F (false,⟨.S,j⟩)).expect f)
    rw [Fin.sum_univ_two,hj,hj]; ring
  refine ⟨?_,?_,rfl⟩
  · rw [show α*δE = ∑ j : Fin 2,α*(middleDiagonal D.F (false,⟨.S,j⟩)).expect f from mul_sum ..]
    refine sum_le_sum fun j _ => ?_
    have h := jointMatchingReserve i hne M C j f hf
    change _ ≤ matchPrice D R j*(env D.F (true,⟨.S,j⟩)) f
    rw [middle_diagonal_eq,←FiniteLaw.expect_eq_signedIntegral]; exact h
  · rw [show (sigmaQ:ℝ)*α*δF = ∑ j : Fin 2,(sigmaQ:ℝ)*α*
        (middleDiagonal D.F (true,⟨.D,foldPat j⟩)).expect f from mul_sum ..]
    refine sum_le_sum fun j _ => ?_
    have h := jointFoldReserve hs hne M j f hf
    change (sigmaQ:ℝ)*D.W.w .D*(middleDiagonal D.F (true,⟨.D,foldPat j⟩)).expect f ≤
      (D.W.w .D*side i-D.W.v .D)*(middleDiagonal D.F (false,⟨.D,foldPat j⟩)).expect f at h
    have hh := mul_le_mul_of_nonneg_left h (mul_nonneg (inv_nonneg.mpr D.P_pos.le) (sq_nonneg r))
    have hk : k (.inl j) = D.P⁻¹*r^2*(D.W.w .D*side i-D.W.v .D) := by fin_cases j <;> rfl
    rw [hk]
    change _ ≤ _*D.diag .D (foldPat j) f
    rw [diagonal_expect]
    change (sigmaQ:ℝ)*(D.P⁻¹*(D.W.w .D*r^2))*(middleDiagonal D.F (true,⟨.D,foldPat j⟩)).expect f ≤
      _*(middleDiagonal D.F (false,⟨.D,foldPat j⟩)).expect f
    convert hh using 1 <;> ring

end Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle
