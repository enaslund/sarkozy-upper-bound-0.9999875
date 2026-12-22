module

public import Supplement.PhysicalSelectedJointTags

/-! Reserved-cut orders for the physical matching tags in §24a, before summing over
orientation words. A positive outside factor preserves each order under tensor product. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle

open Finset Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.Labellings Sarkozy.PartVRecords
  Sarkozy.MiddleRecords Sarkozy.MiddleComparison Sarkozy.SignedComponents Sarkozy.ClassData
  Sarkozy.BlockSpecPaper Sarkozy.CancellationSteps Sarkozy.MainAnchor Sarkozy.FirstStagePaper
  Sarkozy.PaperNumbers Sarkozy.MiddleRefinement Sarkozy.RecordInduction.Production Sarkozy.TheoremC
  Sarkozy.Allocation Sarkozy.RecordExpansion

noncomputable abbrev jointFrame (b : Blk) (i : Fin 33) (hne : MiddleNonempty (primes b)) :=
  middleFrame (primes b) hne ((root i).law (primes b) hne) (pieceWeights i) (pieceInputs i)
    (by positivity : 0 ≤ 1/√(blockLeast b:ℝ)) (firstInputs.bmin b) (classThree_blockPrimes b)

noncomputable abbrev jointReplacements (b : Blk) (i : Fin 33) (hne : MiddleNonempty (primes b))
    (C : FoldComponents (primes b) hne) :=
  (ofFoldM (primes b) (classThree_blockPrimes b) hne ((root i).law (primes b) hne)
    (pieceWeights i) (pieceInputs i) (by positivity : 0 ≤ 1/√(blockLeast b:ℝ)) (firstInputs.bmin b)
    C MainFinal2.tPaper MainFinal2.tPaper_nonneg MainFinal2.tPaper_le_one (firstInputs.bmin b)
    (prices i).sF (prices i).aF (prices i).ℓ (prices i).sE (prices i).aE).toReplacements

noncomputable def jointMatchingDiag (b : Blk) (i : Fin 33) (hne : MiddleNonempty (primes b))
    (o : Finset (Fin 2)) : SlotMeasure (BlockLabel (primes b)) :=
  ∑ k ∈ o,(jointFrame b i hne).diag .S k

/-- The actual added matching envelope, allowing either one orientation or both. -/
noncomputable def jointMatchingQ (b : Blk) (i : Fin 33) (hne : MiddleNonempty (primes b))
    (C : FoldComponents (primes b) hne) (o : Finset (Fin 2)) : SlotMeasure (BlockLabel (primes b)) :=
  let D := jointFrame b i hne
  let R := jointReplacements b i hne C
  ∑ k ∈ o,sideCoefL D R (side i) (side i) (.inr k) • sideRec D (.inr k)

theorem jointMatchingT_eq (b : Blk) (i : Fin 33) (hne : MiddleNonempty (primes b)) :
    let D := jointFrame b i hne
    D.P⁻¹ • (D.Eadd+D.Hdiag) = (matchingResources b i hne).2 • jointMatchingDiag b i hne univ := by
  intro D
  unfold jointMatchingDiag
  simp only [Fin.sum_univ_two,FrameData.Eadd,FrameData.Hdiag,←add_smul,smul_smul]
  rfl

theorem jointMatchingQ_below (b : Blk) (i : Fin 33) (hne : MiddleNonempty (primes b))
    (C : FoldComponents (primes b) hne) (o : Finset (Fin 2)) :
    reservedCut.Below ((matchingResources b i hne).1 • jointMatchingDiag b i hne o)
      (jointMatchingQ b i hne C o) := by
  let D := jointFrame b i hne
  let R := jointReplacements b i hne C
  let α := (matchingResources b i hne).1
  have hrec (k : Fin 2) : sideRec D (.inr k) = D.diag .S k := by
    apply LinearMap.ext
    intro f
    change env D.F (true,⟨.S,k⟩) f = _
    rw [middle_diagonal_eq,←FiniteLaw.expect_eq_signedIntegral]
    calc _ = (middleDiagonal D.F (false,⟨.S,k⟩)).expect f :=
           matching_diagonal_eq hne ((root i).law (primes b) hne) k f
         _ = _ := by rw [FiniteLaw.expect_eq_signedIntegral]; rfl
  change reservedCut.Positive ((∑ k ∈ o, matchPrice D R k • sideRec D (.inr k)) -
    α • ∑ k ∈ o,D.diag .S k)
  simp only [hrec,Finset.smul_sum,←Finset.sum_sub_distrib]
  apply ReflectionCut.Positive.sum
  intro k _
  have h : 0 ≤ matchPrice D R k - α := sub_nonneg.mpr (jointMatchingPrice i hne ((root i).law _ hne) C k)
  have hh := (D.diag_positive .S k).smul h
  convert hh using 1
  module

section Tensor

variable {J : Type} [Fintype J] [DecidableEq J] {X : J → Type} [∀ j,Fintype (X j)] [∀ j,DecidableEq (X j)]

/-- Loewner order for a collection of disjoint tag sets with a common diagonal.
The coefficient is summed only over the eligible tag sets. -/
theorem jointTagTensor_below (D Q : ∀ j, SlotMeasure (X j)) (a v : J → ℝ)
    (hD : ∀ j,reservedCut.Positive (D j)) (ha : ∀ j,0 ≤ a j) (hv : ∀ j,0 ≤ v j)
    (hQ : ∀ j,reservedCut.Below (a j • D j) (Q j)) (sets : Finset (Finset J)) {k : ℝ}
    (hk : k ≤ ∑ s ∈ sets, ∏ j, if j ∈ s then a j else v j) :
    reservedCut.Below (k • tensorLaw D)
      (∑ s ∈ sets, tensorLaw (fun j => if j ∈ s then Q j else v j • D j)) := by
  let w (s : Finset J) := ∏ j,if j ∈ s then a j else v j
  let M (s : Finset J) := tensorLaw (fun j => if j ∈ s then Q j else v j • D j)
  have hsite (s : Finset J) : reservedCut.Below (w s • tensorLaw D) (M s) := by
    dsimp only [w,M]
    rw [←tensorLaw_smul]
    apply below_tensorLaw
    · intro j
      split_ifs
      · exact (hD j).smul (ha j)
      · exact (hD j).smul (hv j)
    · intro j
      split_ifs
      · exact hQ j
      · exact below_refl _ _
  have h := (ReflectionCut.Positive.tensor hD).smul (sub_nonneg.mpr hk)
  have hscale : reservedCut.Below (k • tensorLaw D) ((∑ s ∈ sets,w s) • tensorLaw D) := by
    change reservedCut.Positive (_ - _)
    convert h using 1
    dsimp only [w]
    module
  apply hscale.trans
  change reservedCut.Positive ((∑ s ∈ sets,M s) - (∑ s ∈ sets,w s) • tensorLaw D)
  rw [Finset.sum_smul,←sum_sub_distrib]
  exact ReflectionCut.Positive.sum _ fun s _ => hsite s

private theorem tagWeightTotals (a v : J → ℝ) :
    (∑ s : Finset J,∏ j, if j ∈ s then a j else v j) = ∏ j,(v j+a j) ∧
    (∑ s ∈ (univ : Finset (Finset J)).erase ∅,∏ j, if j ∈ s then a j else v j) =
      (∏ j,(v j+a j)) - ∏ j,v j := by
  classical
  have h (s : Finset J) : (∏ j,if j ∈ s then a j else v j) =
      (∏ j ∈ s,a j)*∏ j ∈ sᶜ,v j := by
    rw [←prod_mul_prod_compl s]
    congr 1
    · exact prod_congr rfl fun j hj => ite_eq_left hj
    · exact prod_congr rfl fun j hj => ite_eq_right (mem_compl.mp hj)
  have he : (∑ s : Finset J,∏ j,if j ∈ s then a j else v j) = ∏ j,(v j+a j) := by
    simp only [h,←Fintype.prod_add,add_comm]
  refine ⟨he,?_⟩
  have he' := sum_erase_add (univ : Finset (Finset J)) (fun s => ∏ j,if j ∈ s then a j else v j) (mem_univ ∅)
  simp only [notMem_empty,↓reduceIte,he] at he'
  exact eq_sub_of_add_eq he'

/-- The pair, single and invariant allocations hold as cut orders for every
orientation word. Consequently they can be evaluated on real half-functions
of either sign, also in a tensor product with positive outside records. -/
theorem jointMatchingTensor (b : J → Blk) (i : J → Fin 33) (hs : ∀ j,blockSite (b j) = .inl (i j))
    (hne : ∀ j,MiddleNonempty (primes (b j))) (C : ∀ j,FoldComponents (primes (b j)) (hne j))
    (o : J → Finset (Fin 2)) :
    let a := fun j => (matchingResources (b j) (i j) (hne j)).1
    let v := fun j => (matchingResources (b j) (i j) (hne j)).2
    let d := fun j => jointMatchingDiag (b j) (i j) (hne j) (o j)
    let q := fun j => jointMatchingQ (b j) (i j) (hne j) (C j) (o j)
    let z := fun j => a j/v j
    let T := (∏ j, v j) • tensorLaw d
    let tagged := fun (s : Finset J) => tensorLaw (fun j => if j ∈ s then q j else v j • d j)
    let nonemptyTags := ∑ s ∈ (univ : Finset (Finset J)).erase ∅,tagged s
    let allTags := ∑ s : Finset J,tagged s
    let n := Fintype.card J
    reservedCut.Below (((eta0:ℝ)*secondSum z) • T) nonemptyTags ∧
    reservedCut.Below (((zeta0:ℝ)*firstSum z) • T) allTags ∧
    (2 ≤ n → n ≤ 10 → reservedCut.Below (((etaQ n:ℝ)*secondSum z) • T) nonemptyTags) ∧
    (1 ≤ n → n ≤ 9 → reservedCut.Below (((zetaQ n:ℝ)*firstSum z) • T) allTags) ∧
    reservedCut.Below (((rhoQ:ℝ)^n) • T) allTags := by
  intro a v d q z T tagged nonemptyTags allTags n
  have hd j : reservedCut.Positive (d j) := ReflectionCut.Positive.sum _ fun k _ =>
    (jointFrame (b j) (i j) (hne j)).diag_positive .S k
  have hp j := jointMatchingRatio (hs j) (hne j) ((root (i j)).law _ (hne j))
  have hQ j := jointMatchingQ_below (b j) (i j) (hne j) (C j) (o j)
  obtain ⟨hall,hneT⟩ := tagWeightTotals a v
  have hn {k : ℝ} (h : (∏ j,v j)*k ≤ (∏ j,(v j+a j)) - ∏ j,v j) :
      reservedCut.Below (k • T) nonemptyTags := by
    dsimp only [T]
    rw [smul_smul,mul_comm k]
    apply jointTagTensor_below d q a v hd (fun j => (hp j).1.le) (fun j => (hp j).2.1.le) hQ
    exact h.trans_eq hneT.symm
  have hf {k : ℝ} (h : (∏ j,v j)*k ≤ ∏ j,(v j+a j)) :
      reservedCut.Below (k • T) allTags := by
    dsimp only [T]
    rw [smul_smul,mul_comm k]
    apply jointTagTensor_below d q a v hd (fun j => (hp j).1.le) (fun j => (hp j).2.1.le) hQ
    exact h.trans_eq hall.symm
  obtain ⟨e,o',ef,ofn,pure⟩ := jointAllocations b i hs hne
  exact ⟨hn e,hf o',fun l u => hn (ef l u),fun l u => hf (ofn l u),hf ((mul_comm _ _).le.trans pure)⟩

end Tensor

end Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle
