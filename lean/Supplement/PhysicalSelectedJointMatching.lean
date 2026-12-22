module

public import Supplement.PhysicalSelectedJointResources

/-! The two-layer reference matching and its one-layer companion induce the
same reserved diagonal, including after tensoring all primes of a block. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle

open Finset Sarkozy.SignedGram Sarkozy.TraceMixing Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.Labellings
  Sarkozy.PartVRecords Sarkozy.RecordInduction.Production Sarkozy.MiddleComparison Sarkozy.TheoremC
  Sarkozy.MiddleRecords Sarkozy.BlockSpecPaper Sarkozy.CancellationSteps Sarkozy.MainAnchor
  Sarkozy.FirstStagePaper Sarkozy.SignedComponents Sarkozy.MiddleRefinement
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

theorem matching_half_eq (h₂ : (injLabellings F (matchGraph (Fin 2))).Nonempty)
    (h₁ : (injLabellings F (matchGraph (Fin 1))).Nonempty) :
    (graphLaw (matchGraph (Fin 2)) h₂).map res0 = graphLaw (matchGraph (Fin 1)) h₁ := by
  have hn : (0:ℝ) < ((injLabellings F (matchGraph (Fin 2))).card:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr h₂)
  rw [card_inj2 h₂] at hn
  have hD : D3 F ≠ 0 := right_ne_zero_of_mul hn.ne'
  apply PartVLaws.law_ext; intro z
  have he (y : Fin 3 × Fin 2 → F) : res0 y = z ↔ (layerSplit y).1 = layerOne z := by
    change res0 y = z ↔ layerOne (res0 y) = layerOne z
    exact layerOne.injective.eq_iff.symm
  have hw (y : Fin 3 × Fin 2 → F) : (graphLaw (matchGraph (Fin 2)) h₂).weight y =
      if Function.Injective (layerSplit y).1 ∧ DisjTriple (layerSplit y).1 (layerSplit y).2 then
        1/(N1 F*D3 F) else 0 := by
    change (if y ∈ _ then _ else _) = _
    simp only [mem_inj_match2_iff,injective_split_iff,card_inj2 h₂]
    rfl
  change (∑ y,if res0 y = z then (graphLaw _ h₂).weight y else 0) =
    (if z ∈ _ then _ else _)
  simp only [mem_inj_match1_iff,injective_one_iff,card_inj1 h₁]
  simp only [he,hw]
  rw [show (∑ y : Fin 3 × Fin 2 → F, if (layerSplit y).1=layerOne z then
      (if Function.Injective (layerSplit y).1 ∧ DisjTriple (layerSplit y).1 (layerSplit y).2 then
        1/(N1 F*D3 F) else 0) else 0) =
      ∑ x : (Fin 3 → F)×(Fin 3 → F), if x.1=layerOne z then
      (if Function.Injective x.1 ∧ DisjTriple x.1 x.2 then 1/(N1 F*D3 F) else 0) else 0
      from Fintype.sum_equiv layerSplit _ _ fun _ => rfl,Fintype.sum_prod_type]
  rw [sum_eq_single (layerOne z)]
  · by_cases hz : Function.Injective (layerOne z)
    · simp only [hz,↓reduceIte,true_and]
      have hdisj := sum_disj (layerOne z) hz
      rw [show (∑ b,if DisjTriple (layerOne z) b then 1/(N1 F*D3 F) else 0) =
          (∑ b,if DisjTriple (layerOne z) b then (1:ℝ) else 0)/(N1 F*D3 F) by
            rw [sum_div]; apply sum_congr rfl; intro b _; split_ifs <;> simp]
      rw [hdisj]; field_simp
    · simp only [hz,↓reduceIte,false_and,sum_const_zero]
  · intro b _ hb; simp only [hb,↓reduceIte,sum_const_zero]
  · intro h; exact (h (mem_univ _)).elim

theorem matching_diagonal_eq {b : Blk} (hne : MiddleNonempty (primes b))
    (root : FiniteLaw (ZMod 6 × Fin 2 → BlockLabel (primes b))) (j : Fin 2)
    (f : (Slot → BlockLabel (primes b)) → ℝ) :
    let M := middleBlockFieldLaws (primes b) hne root
    (middleDiagonal M (true,⟨.S,j⟩)).expect f = (middleDiagonal M (false,⟨.S,j⟩)).expect f := by
  intro M
  change (emit _ _).expect f = (emit _ _).expect f
  rw [expect_emit,expect_emit]
  let μ₁ i := graphLaw (matchGraph (Fin 1)) (hne.E1 i)
  let μ₂ i := graphLaw (matchGraph (Fin 2)) (hne.E2 i)
  let g (x : Fin 3 × Fin 1 → BlockLabel (primes b)) := f (x ∘ middleDiagonalEmission .S j)
  have eq : (fun i => (μ₂ i).map res0) = μ₁ := funext fun i => matching_half_eq _ _
  change (FiniteLaw.tensor μ₂).expect _ = (FiniteLaw.tensor μ₁).expect g
  rw [←eq,DensityMoments.expect_tensor_map]
  exact EnvelopeInputs.expect_tensor_eq_pi μ₂ (fun y => f (y ∘ middleDiagonalEmission .S j))

/-- The α allocation uses the actual positive matching envelope on the left-hand side
of the comparison and the same reserved diagonal as the matching term in the mean. -/
theorem jointMatchingReserve {b : Blk} (i : Fin 33) (hne : MiddleNonempty (primes b))
    (root : FiniteLaw (ZMod 6 × Fin 2 → BlockLabel (primes b))) (C : FoldComponents (primes b) hne)
    (j : Fin 2) (f : (Slot → BlockLabel (primes b)) → ℝ) (hf : ∀ x, 0 ≤ f x) :
    let r := 1/√(blockLeast b:ℝ)
    let κ := prices i
    let D := middleFrame (primes b) hne root (pieceWeights i) (pieceInputs i)
      (by positivity : 0 ≤ r) (firstInputs.bmin b) (classThree_blockPrimes b)
    let R := (ofFoldM (primes b) (classThree_blockPrimes b) hne root (pieceWeights i) (pieceInputs i)
      (by positivity : 0 ≤ r) (firstInputs.bmin b) C MainFinal2.tPaper MainFinal2.tPaper_nonneg
      MainFinal2.tPaper_le_one (firstInputs.bmin b) κ.sF κ.aF κ.ℓ κ.sE κ.aE).toReplacements
    (D.P⁻¹*(D.W.w .D*r^2))*(middleDiagonal D.F (false,⟨.S,j⟩)).expect f ≤
      matchPrice D R j*(middleDiagonal D.F (true,⟨.S,j⟩)).expect f := by
  intro r κ D R
  have he : (middleDiagonal D.F (true,⟨.S,j⟩)).expect f =
      (middleDiagonal D.F (false,⟨.S,j⟩)).expect f := matching_diagonal_eq hne root j f
  rw [he]
  exact mul_le_mul_of_nonneg_right (jointMatchingPrice i hne root C j) (sum_nonneg fun x _ =>
    mul_nonneg ((middleDiagonal D.F (false,⟨.S,j⟩)).nonneg x) (hf x))

end Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle
