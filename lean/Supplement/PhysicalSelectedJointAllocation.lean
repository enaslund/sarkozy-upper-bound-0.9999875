module

public import Supplement.PhysicalSelectedJointMatching
public import Sarkozy.Allocation.Selected

/-! The multiaffine resource allocations of §24a on a set of physical middle blocks,
in the coefficients of the published mean ledger. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle

open Finset Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.Labellings Sarkozy.PartVRecords
  Sarkozy.MiddleRecords Sarkozy.MiddleComparison Sarkozy.ClassData Sarkozy.Allocation
  Sarkozy.BlockSpecPaper Sarkozy.CancellationSteps Sarkozy.MainAnchor Sarkozy.FirstStagePaper
  Sarkozy.PaperNumbers

set_option maxHeartbeats 0 in
theorem allocationCoefficientRows :
    (∀ n : Fin 11, 2 ≤ n.val → etaCoefficient n.val = etaQ n.val) ∧
    (∀ n : Fin 10, 1 ≤ n.val → zetaCoefficient n.val = zetaQ n.val) := by decide +kernel

/-- The invariant matching and fold coefficients of the selected physical frame. -/
noncomputable def matchingResources (b : Blk) (i : Fin 33) (hne : MiddleNonempty (primes b)) : ℝ × ℝ :=
  let r := 1/√(blockLeast b:ℝ)
  let D := middleFrame (primes b) hne ((root i).law (primes b) hne) (pieceWeights i) (pieceInputs i)
    (by positivity : 0 ≤ r) (firstInputs.bmin b) (classThree_blockPrimes b)
  (D.P⁻¹*(D.W.w .D*r^2), D.P⁻¹*(D.W.v .D*r^2+D.hCoef))

/-- All finite backgrounds and the uniform tail use the actual product of matching
weights. Selecting two matching positions discards the empty matching set. Selecting
one keeps the full product. The enhanced coefficients agree with those in the ledger. -/
theorem jointAllocations {J : Type} [Fintype J] [DecidableEq J] (b : J → Blk) (i : J → Fin 33)
    (hs : ∀ j, blockSite (b j) = .inl (i j)) (hne : ∀ j, MiddleNonempty (primes (b j))) :
    let α := fun j => (matchingResources (b j) (i j) (hne j)).1
    let β := fun j => (matchingResources (b j) (i j) (hne j)).2
    let z := fun j => α j/β j
    let B := ∏ j,β j
    let U := ∏ j,(β j+α j)
    let n := Fintype.card J
    B*((eta0:ℝ)*secondSum z) ≤ U-B ∧ B*((zeta0:ℝ)*firstSum z) ≤ U ∧
      (2 ≤ n → n ≤ 10 → B*((etaQ n:ℝ)*secondSum z) ≤ U-B) ∧
      (1 ≤ n → n ≤ 9 → B*((zetaQ n:ℝ)*firstSum z) ≤ U) ∧
      (rhoQ:ℝ)^n*B ≤ U := by
  intro α β z B U n
  have h j := jointMatchingRatio (hs j) (hne j) ((root (i j)).law _ (hne j))
  have hp j : 0 < β j := (h j).2.1
  have hz j : (resourceLower:ℝ) ≤ z j ∧ z j ≤ (resourceUpper:ℝ) := by
    have ht := (h j).2.2.2.2
    change 1/(ratioR:ℝ) ≤ z j ∧ z j ≤ 1/2 at ht
    simpa only [resourceLower,resourceUpper,resourceRatio,ratioR,Rat.cast_div,Rat.cast_one,
      Rat.cast_ofNat] using ht
  have hz0 j : 0 ≤ z j ∧ z j ≤ 1/2 := by
    exact ⟨div_nonneg (h j).1.le (hp j).le,(h j).2.2.2.2.2⟩
  have hB : 0 ≤ B := prod_nonneg fun j _ => (hp j).le
  have hBU : B*onePlusProduct z = U := by
    change (∏ j,β j)*(∏ j,(1+α j/β j)) = ∏ j,(β j+α j)
    rw [←prod_mul_distrib]
    apply prod_congr rfl; intro j _
    field_simp [(hp j).ne']
  have first {k : ℝ} (h : k*firstSum z ≤ onePlusProduct z) : B*(k*firstSum z) ≤ U :=
    (mul_le_mul_of_nonneg_left h hB).trans_eq hBU
  have second {k : ℝ} (h : k*secondSum z ≤ onePlusProduct z-1) : B*(k*secondSum z) ≤ U-B := by
    have hh := mul_le_mul_of_nonneg_left h hB
    rwa [mul_sub,hBU,mul_one] at hh
  refine ⟨second (by simpa only [eta0,Rat.cast_div,Rat.cast_ofNat] using eta_uniform hz0),
    first (by simpa only [zeta0,Rat.cast_div,Rat.cast_ofNat] using zeta_uniform hz0),?_,?_,?_⟩
  · intro h2 h10
    have e := allocationCoefficientRows.1 ⟨n,by omega⟩ h2
    change etaCoefficient n = etaQ n at e
    rw [←e]
    exact second (eta_selected h2 h10 hz)
  · intro h1 h9
    have e := allocationCoefficientRows.2 ⟨n,by omega⟩ h1
    change zetaCoefficient n = zetaQ n at e
    rw [←e]
    exact first (zeta_selected h1 h9 hz)
  · have hρ : (rhoQ:ℝ) = 1+1/(ratioR:ℝ) := by norm_num [rhoQ,ratioR]
    have hbound : (rhoQ:ℝ)^n ≤ onePlusProduct z := by
      rw [show (rhoQ:ℝ)^n = ∏ _ : J,(rhoQ:ℝ) by simp [n]]
      exact prod_le_prod₀ (fun _ _ => by norm_num [rhoQ,ratioR]) fun j _ => by
        rw [hρ]
        exact add_le_add_right (h j).2.2.2.2.1 _
    rw [mul_comm _ B]
    exact (mul_le_mul_of_nonneg_left hbound hB).trans_eq hBU

end Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle
