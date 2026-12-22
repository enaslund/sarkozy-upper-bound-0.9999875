module

public import Supplement.PhysicalSelectedJointAllocation

/-! The physical H correction and the outside price assignment in the first
of the four middle mean allocations in §24a. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle

open Finset Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.Labellings Sarkozy.PartVRecords
  Sarkozy.MiddleRecords Sarkozy.MiddleComparison Sarkozy.MeanCredit2
  Sarkozy.BlockSpecPaper Sarkozy.CancellationSteps Sarkozy.MainAnchor Sarkozy.FirstStagePaper
  Sarkozy.PaperNumbers

/-- On the actual two matching diagonals, the pointwise H price fits the
ledger factor times the positive E-add and polarization records. -/
theorem jointOutsideCorrection {b : Blk} {i : Fin 33} (hs : blockSite b = .inl i)
    (hne : MiddleNonempty (primes b)) (M : FiniteLaw (ZMod 6 × Fin 2 → BlockLabel (primes b)))
    (f : (Slot → BlockLabel (primes b)) → ℝ) (hf : ∀ z, 0 ≤ f z) :
    let r := 1/√(blockLeast b:ℝ)
    let D := middleFrame (primes b) hne M (pieceWeights i) (pieceInputs i)
      (by positivity : 0 ≤ r) (firstInputs.bmin b) (classThree_blockPrimes b)
    D.P⁻¹ * D.Hdiag f ≤ (rhoHq:ℝ)*(D.P⁻¹*(D.Eadd + D.Gpol) f) := by
  intro r D
  let bl := (blockLeast b:ℝ)
  have hx := siteStart_le_blockLeast b
  rw [hs] at hx
  have hb : (36:ℝ) < bl := lt_of_lt_of_le (BlockAdapter.pieceStart_gt_36 i)
    (Nat.cast_le.mpr (show pieceStart i ≤ blockLeast b from hx))
  have hr : 0 < r := one_div_pos.mpr (Real.sqrt_pos.mpr (by linarith))
  have hd : 0 < r*(bl-3) := mul_pos hr (by linarith)
  have hc : 6/(r*(bl-3)) ≤ 2*(rhoHq:ℝ) := jointCorrectionScale hs
  have hp : 0 ≤ (rhoHq:ℝ) := by norm_num [rhoHq]
  have hw : 0 < D.W.w .D := by
    change 0 < ((CompletionData.record i).wD:ℝ)
    exact_mod_cast (pieceResourceGates i).1
  have hv : 2*D.W.w .D ≤ D.W.v .D := by
    apply (le_div_iff₀ hw).mp
    have h := (Rat.cast_le (K:=ℝ)).mpr (pieceResourceGates i).2.1
    push_cast at h; exact h
  have hcoef : D.hCoef ≤ (rhoHq:ℝ)*(D.W.v .D*r^2) := calc
    _ = (6/(r*(bl-3)))*(D.W.w .D*r^2) := by
      change 2*D.W.w .S*r*(3/(bl-3)) = _
      rw [show D.W.w .S = D.W.w .D by rfl]
      field_simp [hr.ne',(show bl-3≠0 by linarith)]
      ring
    _ ≤ (2*(rhoHq:ℝ))*(D.W.w .D*r^2) :=
      mul_le_mul_of_nonneg_right hc (mul_nonneg hw.le (sq_nonneg _))
    _ = (rhoHq:ℝ)*((2*D.W.w .D)*r^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hv (sq_nonneg _)) hp
  let d := (D.diag .S (0:Fin 2) + D.diag .S (1:Fin 2)) f
  have hn : 0 ≤ d := add_nonneg (D.diag_nonneg _ _ f hf) (D.diag_nonneg _ _ f hf)
  have hg : 0 ≤ D.Gpol f := (D.records_nonneg
    (add_nonneg (pieceInputs_nonneg i).2.2.1 (pieceInputs_nonneg i).2.2.2.2.1)
    (show 3 < bl by linarith)).2.2.2.1 f hf
  have hh : D.Hdiag f ≤ (rhoHq:ℝ)*D.Eadd f := by
    change D.hCoef*d ≤ (rhoHq:ℝ)*((D.W.v .D*r^2)*d)
    rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right hcoef hn
  have he : D.Eadd f ≤ (D.Eadd+D.Gpol) f := le_add_of_nonneg_right hg
  calc _ ≤ D.P⁻¹*((rhoHq:ℝ)*(D.Eadd+D.Gpol) f) :=
          mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_left he hp)) (inv_nonneg.mpr D.P_pos.le)
       _ = _ := by ring

/-- Fill the physical outside prices while retaining all H mass. This applies
to any finite collection of nonnegative prices subject to the given total. -/
theorem jointOutsideFill {J : Type} [Fintype J] (e h : J → ℝ)
    (hdom : ∀ j, h j ≤ (rhoHq:ℝ)*e j) {U : ℝ} (hU : (∑ j,e j)+(∑ j,h j) ≤ U) :
    ∃ E : ℝ, E+(∑ j,h j)=U ∧ (∑ j,e j) ≤ E ∧ U/(1+(rhoHq:ℝ)) ≤ E := by
  let H := ∑ j,h j
  let E := U-H
  have hr : 0 ≤ (rhoHq:ℝ) := by norm_num [rhoHq]
  have he : (∑ j,e j) ≤ E := (le_sub_iff_add_le).mpr hU
  have hh : H ≤ (rhoHq:ℝ)*E := calc
    _ ≤ ∑ j,(rhoHq:ℝ)*e j := sum_le_sum fun j _ => hdom j
    _ = (rhoHq:ℝ)*(∑ j,e j) := (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left he hr
  refine ⟨E,sub_add_cancel _ _,he,(div_le_iff₀ (by linarith)).mpr ?_⟩
  have hsum : E+H=U := sub_add_cancel _ _
  rw [add_comm 1, mul_add, mul_one, mul_comm E (rhoHq:ℝ)]
  linarith

end Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle
