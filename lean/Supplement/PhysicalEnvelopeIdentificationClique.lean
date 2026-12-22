module

public import Sarkozy.CliqueDeletion.Agreement
public import Sarkozy.DensityMoments.PrefixCopies

/-! The reflection-closed equality event deleted in the selected physical
construction has twelve disjoint pairs. Both conditional half marginals
and the discrepancy from the six-query deletion can be computed exactly. -/

@[expose] public section

namespace Sarkozy.RecordInduction.ClosedClique
open Finset Sarkozy.CliqueDeletion Sarkozy.DensityMoments Sarkozy.PartV Sarkozy.PartVLaws
open Sarkozy.BlockAnchor Sarkozy.MainAnchor Sarkozy.CancellationSteps

abbrev Pairs := Chamber × Bool

def minusIndex (j : Pairs) : reservedCut.Half := if j.2 then sourceHalf j.1 else targetHalf j.1

def plusIndex (j : Pairs) : reservedCut.Half := if j.2 then targetHalf j.1 else sourceHalf j.1

theorem minusIndex_injective : Function.Injective minusIndex := by decide +kernel

noncomputable def closedMass (ℓ : ℕ) : ℝ := 1-(1-1/(2:ℝ)^ℓ)^12

variable (p : ℕ) [Fact p.Prime] (ℓ : ℕ)

local notation "X" => ZMod (p^(2*ℓ))
local notation "Q" => MainAnchor.paperQueries
local notation "μ" => cliqueIidLaw p ℓ

private theorem closed_split (q : PrefixData p ℓ) (xp xm : reservedCut.Half → Fin ℓ → Bool) :
    symQueryEq Q (fun v => prefixLabel p ℓ q ((halfSplit reservedCut (Fin ℓ → Bool)).symm (xp,xm) v)) ↔
      ∃ j : Pairs, xm (minusIndex j) = xp (plusIndex j) := by
  let z := (halfSplit reservedCut (Fin ℓ → Bool)).symm (xp,xm)
  have hs (j) : z (querySource j) = xp (sourceHalf j) := halfSplit_symm_half _ _ (querySource_mem j)
  have ht (j) : z (queryTarget j) = xm (targetHalf j) := halfSplit_symm_out _ _ (queryTarget_not_mem j)
  have hfs (j) : z (reservedCut.flip (querySource j)) = xm (sourceHalf j) := by
    rw [show z (reservedCut.flip (querySource j)) = _ from
      halfSplit_symm_out reservedCut (xp,xm) (reservedCut.flip_not_mem (querySource_mem j))]
    exact congrArg xm (Subtype.ext (reservedCut.flip_flip _))
  have hft (j) : z (reservedCut.flip (queryTarget j)) = xp (targetHalf j) :=
    halfSplit_symm_half _ _ ((reservedCut.crosses _).2 (queryTarget_not_mem j))
  change (∃ j, prefixLabel p ℓ q (z (MainAnchor.paperQueries.source j)) = prefixLabel p ℓ q (z (MainAnchor.paperQueries.target j)) ∨
    prefixLabel p ℓ q (z (reservedCut.flip (MainAnchor.paperQueries.source j))) = prefixLabel p ℓ q (z (reservedCut.flip (MainAnchor.paperQueries.target j)))) ↔ _
  simp only [paperQueries_source_eq,paperQueries_target_eq,(prefixLabel_injective p ℓ q).eq_iff,hs,ht,hfs,hft]
  constructor
  · rintro ⟨j,h | h⟩
    · exact ⟨(j,false),h.symm⟩
    · exact ⟨(j,true),h⟩
  · rintro ⟨⟨j,b⟩,h⟩
    cases b
    · exact ⟨j,Or.inl h.symm⟩
    · exact ⟨j,Or.inr h⟩

private theorem closed_given (a : Pairs → Fin ℓ → Bool) :
    (FiniteLaw.uniform (reservedCut.Half → Fin ℓ → Bool)).expect
      (fun y => if ∃ j, y (minusIndex j) = a j then (1:ℝ) else 0) = closedMass ℓ := by
  rw [expect_exists_eq minusIndex minusIndex_injective a,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  simp only [closedMass,show Fintype.card Pairs = 12 from rfl,Nat.cast_pow,Nat.cast_ofNat]

/-- Conditional on a full half labeling, deleting the reflected queries too
costs the same twelve-pair probability at every value of that half. -/
theorem closed_plus (F : (reservedCut.Half → X) → ℝ) :
    ∑ z, restrictW μ (symQueryEq Q) z * F (fun v => z v.1) = closedMass ℓ * (halfMarginal p ℓ).expect F := by
  rw [sum_restrictW_mul,expect_halfMarginal_split,expect_cliqueIidLaw,← FiniteLaw.expect_const_mul]
  refine FiniteLaw.expect_congr _ fun q => ?_
  rw [expect_uniform_halfSplit reservedCut,← FiniteLaw.expect_const_mul]
  refine FiniteLaw.expect_congr _ fun xp => ?_
  let val := F (fun v => prefixLabel p ℓ q (xp v))
  let u := FiniteLaw.uniform (reservedCut.Half → Fin ℓ → Bool)
  have he (xm : reservedCut.Half → Fin ℓ → Bool) : (fun v : reservedCut.Half => prefixLabel p ℓ q
      ((halfSplit reservedCut (Fin ℓ → Bool)).symm (xp,xm) v.1)) = (fun v => prefixLabel p ℓ q (xp v)) := by
    funext v; rw [halfSplit_symm_half _ _ v.2]
  simp_rw [he,closed_split]
  change u.expect (fun xm => if ∃ j, xm (minusIndex j)=xp (plusIndex j) then val else 0) = _
  have ht (xm : reservedCut.Half → Fin ℓ → Bool) : (if ∃ j, xm (minusIndex j)=xp (plusIndex j) then val else 0) =
      (if ∃ j, xm (minusIndex j)=xp (plusIndex j) then (1:ℝ) else 0)*val := by split_ifs <;> simp
  simp_rw [ht]
  rw [FiniteLaw.expect_mul_const,closed_given]

theorem closed_marginals : DeletionMarginals reservedCut (restrictW μ (symQueryEq Q)) (closedMass ℓ) (halfMarginal p ℓ) := by
  refine ⟨closed_plus p ℓ,fun F => ?_⟩
  rw [← closed_plus p ℓ F,sum_restrictW_mul,sum_restrictW_mul]
  let H := fun z : Slot → X => if symQueryEq Q z then F (fun v : reservedCut.Half => z v.1) else 0
  have h := cliqueIidLaw_perm_inv p ℓ reservedCut.flip H
  simpa only [H,symQueryEq_flip,Function.comp_apply] using h

theorem eventMass_closed : eventMass μ (symQueryEq Q) = closedMass ℓ := by
  simpa only [eventMass,mul_one,FiniteLaw.expect_const] using closed_plus p ℓ (fun _ => 1)

theorem eventMass_six : eventMass μ (queryEq Q) = prefixEta ℓ := by
  have hh := deletion_plus p ℓ (fun _ => 1)
  simp only [mul_one,FiniteLaw.expect_const] at hh
  rw [← hh]
  apply sum_congr rfl
  intro z _
  simp only [restrictW,deletedWeight,queryEq,QueryEq,paperQueries_source_eq,paperQueries_target_eq]

theorem six_lt_closed (hℓ : 1 ≤ ℓ) : prefixEta ℓ < closedMass ℓ := by
  let b := 1 - 1/(2:ℝ)^ℓ
  have h0 : 0 < b := sub_pos.mpr (by rw [div_lt_one (by positivity)]; exact one_lt_pow₀ (by norm_num) (by omega))
  have h1 : b < 1 := sub_lt_self _ (by positivity)
  change 1-b^6 < 1-b^12
  have hh : b^12 < b^6 := pow_lt_pow_right_of_lt_one₀ h0 h1 (by decide : 6 < 12)
  linarith

/-- At every independent-draw prefix prime with at least one digit pair,
the physical deletion differs strictly in mass from the manuscript's. -/
theorem deletion_ne (hℓ : 1 ≤ ℓ) : restrictW μ (symQueryEq Q) ≠ restrictW μ (queryEq Q) := by
  intro h
  have hmass : eventMass μ (symQueryEq Q) = eventMass μ (queryEq Q) := congrArg (fun w : (Slot → X) → ℝ => ∑ z, w z) h
  rw [eventMass_closed,eventMass_six] at hmass
  exact (six_lt_closed ℓ hℓ).ne hmass.symm

variable {B : Type} [DecidableEq B] (blockOf : PaperJ0 → B) (q : PrefixCoord)

theorem physical_deleted_mass (hp : 2^16 ≤ q.1.1) : (cliqueDeletion blockOf q).ω = closedMass digitPairs := by
  rw [cliqueDeletion_ω,prefixAtomLaw_mass,prefixLaw,ite_eq_left hp,eventMass_closed]

end Sarkozy.RecordInduction.ClosedClique
