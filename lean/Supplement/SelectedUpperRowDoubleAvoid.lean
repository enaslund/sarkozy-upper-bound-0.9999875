module

public import Supplement.SelectedUpperRowDoubleEdges
public import Sarkozy.Cuts.RestrictionInj

/-! Injectivity and avoidance under a product of six coordinate laws. -/
@[expose] public section
open scoped BigOperators
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.DoubleE

open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.JointRows Sarkozy.JointRows.StarOps
  Sarkozy.ExtractionK Sarkozy.Peyre

variable {p : ℕ} [Fact p.Prime]

theorem tuple_mem (M : Finset (ZMod p)) (x : Fin 6 → ZMod p) :
    x∈tuples M ↔ Function.Injective x ∧ ∀ i, x i∉M := by simp [tuples,mem_pinLab_iff,zeroPins]

theorem weight_bound (ν : Fin 6 → FiniteLaw (ZMod p)) {κ : ℝ}
    (hκ : ∀ i a, (ν i).weight a≤κ/p) (M : Finset (ZMod p)) :
    1-(15+6*(M.card:ℝ))*(κ/p) ≤ prob (blockLaw ν) (fun y => y∈tuples M) := by
  let B (i : Fin 6) (a : ZMod p) (y : Fin 6 → ZMod p) := if y i=a then (1:ℝ) else 0
  have h0 (i a y) : 0≤B i a y := by unfold B; split <;> norm_num
  have pt (y : Fin 6 → ZMod p) : ind Function.Injective y ≤ ind (fun u => u∈tuples M) y +
      ∑ i, ∑ a∈M, B i a y := by
    have hs : 0 ≤ ∑ i, ∑ a∈M, B i a y := sum_nonneg fun i _ => sum_nonneg fun a _ => h0 i a y
    by_cases h : Function.Injective y
    · rw [ind_of_pos h]
      by_cases hm : ∀ i, y i∉M
      · rw [ind_of_pos ((tuple_mem M y).mpr ⟨h,hm⟩)]; linarith
      · obtain ⟨i,hi⟩ := not_forall.mp hm
        have hf : y i∈M := not_not.mp hi
        have hterm : B i (y i) y ≤ ∑ a∈M, B i a y := single_le_sum (fun a _ => h0 i a y) hf
        have hsum : (∑ a∈M, B i a y) ≤ ∑ j, ∑ a∈M, B j a y :=
          single_le_sum (fun j _ => sum_nonneg fun a _ => h0 j a y) (mem_univ i)
        have hn := ind_nonneg (fun u => u∈tuples M) y
        simp only [B,↓reduceIte] at hterm
        linarith
    · rw [ind_of_neg h]; exact add_nonneg (ind_nonneg _ _) hs
  have h := (blockLaw ν).expect_mono pt
  have hB (i a) : (blockLaw ν).expect (B i a)=(ν i).weight a := by
    exact (expect_eval ν i (fun t => if t=a then (1:ℝ) else 0)).trans (Cuts.expect_indicator_eq (ν i) a)
  simp only [FiniteLaw.expect_add,Peyre.expect_sum,hB] at h
  have hsum : (∑ i, ∑ a∈M, (ν i).weight a) ≤ 6*(M.card:ℝ)*(κ/p) := by
    calc
      _ ≤ ∑ _i : Fin 6, ∑ _a∈M, κ/p := sum_le_sum fun i _ => sum_le_sum fun a _ => hκ i a
      _ = _ := by simp; ring
  have hh := Cuts.prob_injective_ge ν (κ:=κ) (fun i a => by simpa only [ZMod.card] using hκ i a)
  change 1-((Fintype.card (Fin 6)).choose 2:ℝ)*(κ/Fintype.card (ZMod p)) ≤
    (blockLaw ν).expect (ind Function.Injective) at hh
  rw [Fintype.card_fin,show Nat.choose 6 2=15 by decide,ZMod.card] at hh
  norm_cast at hh
  change _ ≤ (blockLaw ν).expect (ind (fun y => y∈tuples M))
  nlinarith only [h,hh,hsum]

theorem iid_lower (M : Finset (ZMod p)) (hM : M.card ≤ 6) :
    1-51*(√(p:ℝ))⁻¹^2 ≤ prob (iid p) (fun y => y∈tuples M) := by
  have h := weight_bound (coord p) (κ:=1) (fun i a => by simp [coord,FiniteLaw.uniform,one_div]) M
  have hm : (M.card:ℝ)≤6 := by exact_mod_cast hM
  rw [inv_pow,Real.sq_sqrt (Nat.cast_nonneg p)]
  rw [one_div] at h
  exact le_trans (by nlinarith only [mul_le_mul_of_nonneg_right hm (inv_nonneg.mpr (Nat.cast_nonneg p))]) h

theorem iid_pos (hp : 10^14≤p) (M : Finset (ZMod p)) (hM : M.card ≤ 6) :
    0 < prob (iid p) (fun y => y∈tuples M) := by
  have h := iid_lower M hM
  have hr := pow_le_pow_left₀ (inv_nonneg.mpr (Real.sqrt_nonneg (p:ℝ))) (RowFoldE.inv_sqrt_le hp) 2
  linarith

theorem reference (M : Finset (ZMod p)) (μ : FiniteLaw (Fin 6 → ZMod p))
    (hμ : ∀ x, μ.weight x=if x∈tuples M then ((tuples M).card:ℝ)⁻¹ else 0)
    (hp : 0<prob (iid p) (fun y => y∈tuples M)) :
    μ=condLaw (iid p) (fun y => y∈tuples M) hp := by
  apply Peyre.law_ext
  intro x
  rw [hμ]
  exact (Coll.condLaw_weight_of_const _ _ (tuples M) (fun _ => Iff.rfl)
    (fun _ _ _ _ => rfl) hp x).symm

end Sarkozy.RecordInduction.UpperPrime.JointRows.DoubleE
