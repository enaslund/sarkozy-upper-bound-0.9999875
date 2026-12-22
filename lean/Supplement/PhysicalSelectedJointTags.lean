module

public import Supplement.PhysicalSelectedJointSite

/-! The disjoint matching-tag expansion in §24a on distinct physical middle
blocks. At a marked block the two orientations have their actual joint price. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle

open Finset Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.Labellings Sarkozy.PartVRecords
  Sarkozy.MiddleRecords Sarkozy.MiddleComparison Sarkozy.SignedComponents Sarkozy.ClassData
  Sarkozy.BlockSpecPaper Sarkozy.CancellationSteps Sarkozy.MainAnchor Sarkozy.FirstStagePaper
  Sarkozy.PaperNumbers Sarkozy.MiddleRefinement Sarkozy.RecordInduction.Production Sarkozy.TheoremC
  Sarkozy.Allocation

/-- The matching diagonal, the invariant record T, and the matching envelope Q.
Each is evaluated on the same 72-slot test in its physical frame. -/
noncomputable def matchingTagValues (b : Blk) (i : Fin 33) (hne : MiddleNonempty (primes b))
    (C : FoldComponents (primes b) hne) (f : (Slot → BlockLabel (primes b)) → ℝ) : ℝ × ℝ × ℝ :=
  let r := 1/√(blockLeast b:ℝ)
  let κ := prices i
  let M := (root i).law (primes b) hne
  let D := middleFrame (primes b) hne M (pieceWeights i) (pieceInputs i)
    (by positivity : 0 ≤ r) (firstInputs.bmin b) (classThree_blockPrimes b)
  let R := (ofFoldM (primes b) (classThree_blockPrimes b) hne M (pieceWeights i) (pieceInputs i)
    (by positivity : 0 ≤ r) (firstInputs.bmin b) C MainFinal2.tPaper MainFinal2.tPaper_nonneg
    MainFinal2.tPaper_le_one (firstInputs.bmin b) κ.sF κ.aF κ.ℓ κ.sE κ.aE).toReplacements
  (∑ j : Fin 2,(middleDiagonal D.F (false,⟨.S,j⟩)).expect f,
   D.P⁻¹*(D.Eadd + D.Hdiag) f,
   ∑ j : Fin 2,sideCoefL D R (side i) (side i) (.inr j)*sideRec D (.inr j) f)

private theorem tags_nonempty {J : Type} [Fintype J] [DecidableEq J] (q t : J → ℝ) :
    (∑ s ∈ (univ : Finset (Finset J)).erase ∅, (∏ j ∈ s,q j)*∏ j ∈ sᶜ,t j) =
    (∏ j,(q j+t j)) - ∏ j,t j := by
  rw [Fintype.prod_add]
  have h := sum_erase_add (univ : Finset (Finset J))
    (fun s => (∏ j ∈ s,q j)*∏ j ∈ sᶜ,t j) (mem_univ ∅)
  simp only [prod_empty,compl_empty,one_mul] at h
  exact eq_sub_of_add_eq h

/-- A single simultaneous allocation over each orientation and each possible
Q-tag set. In the pair bound the empty Q set is excluded exactly. Using point
indicators for the local tests gives the inequality at each joint configuration. -/
theorem jointMatchingTags {J : Type} [Fintype J] [DecidableEq J] (b : J → Blk) (i : J → Fin 33)
    (hs : ∀ j, blockSite (b j) = .inl (i j)) (hne : ∀ j, MiddleNonempty (primes (b j)))
    (C : ∀ j, FoldComponents (primes (b j)) (hne j))
    (f : ∀ j, (Slot → BlockLabel (primes (b j))) → ℝ) (hf : ∀ j x, 0 ≤ f j x) :
    let a := fun j => (matchingResources (b j) (i j) (hne j)).1
    let v := fun j => (matchingResources (b j) (i j) (hne j)).2
    let m := fun j => matchingTagValues (b j) (i j) (hne j) (C j) (f j)
    let t := fun j => (m j).2.1
    let q := fun j => (m j).2.2
    let B := ∏ j,t j
    let z := fun j => a j/v j
    let allTags := ∑ s : Finset J,(∏ j ∈ s,q j)*∏ j ∈ sᶜ,t j
    let nonemptyTags := ∑ s ∈ (univ : Finset (Finset J)).erase ∅,(∏ j ∈ s,q j)*∏ j ∈ sᶜ,t j
    let n := Fintype.card J
    B*((eta0:ℝ)*secondSum z) ≤ nonemptyTags ∧ B*((zeta0:ℝ)*firstSum z) ≤ allTags ∧
    (2 ≤ n → n ≤ 10 → B*((etaQ n:ℝ)*secondSum z) ≤ nonemptyTags) ∧
    (1 ≤ n → n ≤ 9 → B*((zetaQ n:ℝ)*firstSum z) ≤ allTags) ∧ (rhoQ:ℝ)^n*B ≤ allTags := by
  intro a v m t q B z allTags nonemptyTags n
  let d := fun j => (m j).1
  have site j := jointSiteResources (hs j) (hne j) (C j) (f j) (hf j)
  have ht j : t j = v j*d j := (site j).1
  have hq j : a j*d j ≤ q j := (site j).2.1
  have hd j : 0 ≤ d j := by
    change 0 ≤ ∑ s : Fin 2,(middleDiagonal (middleBlockFieldLaws (primes (b j)) (hne j)
      ((root (i j)).law _ (hne j))) (false,⟨.S,s⟩)).expect (f j)
    apply sum_nonneg
    intro s _
    exact Finset.sum_nonneg fun x _ => mul_nonneg (FiniteLaw.nonneg _ _) (hf j x)
  have hp j := jointMatchingRatio (hs j) (hne j) ((root (i j)).law _ (hne j))
  let U := ∏ j,(v j+a j)
  let V := ∏ j,v j
  let D := ∏ j,d j
  have hd0 : 0 ≤ D := prod_nonneg fun j _ => hd j
  have hB : B = V*D := by simp only [B,ht,prod_mul_distrib,V,D]
  have hu : U*D ≤ allTags := by
    change (∏ j,(v j+a j))*(∏ j,d j) ≤ ∑ s : Finset J,(∏ j ∈ s,q j)*∏ j ∈ sᶜ,t j
    rw [←Fintype.prod_add,←prod_mul_distrib]
    refine prod_le_prod₀ (fun j _ => mul_nonneg (add_nonneg (hp j).2.1.le (hp j).1.le) (hd j)) fun j _ => ?_
    rw [add_mul,←ht,add_comm (t j)]; exact add_le_add_left (hq j) _
  have hn : nonemptyTags = allTags-B := (tags_nonempty q t).trans (by rw [Fintype.prod_add])
  have full {k : ℝ} (h : V*k ≤ U) : B*k ≤ allTags := by
    rw [hB,mul_right_comm]; exact (mul_le_mul_of_nonneg_right h hd0).trans hu
  have pair {k : ℝ} (h : V*k ≤ U-V) : B*k ≤ nonemptyTags := by
    rw [hn,hB,mul_right_comm,le_sub_iff_add_le,←add_mul]
    exact (mul_le_mul_of_nonneg_right (le_sub_iff_add_le.mp h) hd0).trans hu
  obtain ⟨e,o,ef,ofn,pure⟩ := jointAllocations b i hs hne
  exact ⟨pair e,full o,fun l u => pair (ef l u),fun l u => full (ofn l u),
    (mul_comm _ B).le.trans (full ((mul_comm V _).le.trans pure))⟩

end Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle
