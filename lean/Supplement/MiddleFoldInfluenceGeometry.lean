module

public import Supplement.MiddleFoldInfluenceLaw

/-! Free vertices and influence row sums for the two-layer four-edge fold. -/

@[expose] public section

namespace Sarkozy.RecordInduction.MiddleRow.FoldInfluence
open Finset Sarkozy.Labellings Sarkozy.Influence
local notation "G" => ofLabellings (foldGraph (Fin 2))

private theorem adjacent (u v : Vertex) : (G).Adj u v ↔
    (u.1 = 0 ∧ v.1 = 2) ∨ (v.1 = 0 ∧ u.1 = 2) := by
  simp [Influence.OrientedGraph.Adj, ofLabellings, mem_foldGraph]

private def nbr (j : Fin 3) : Finset Vertex :=
  univ.filter fun v => (j = 0 ∧ v.1 = 2) ∨ (v.1 = 0 ∧ j = 2)

private theorem degree (u : Vertex) : (G).deg u = if u.1 = 1 then 0 else 2 := by
  classical
  unfold Influence.OrientedGraph.deg
  have hs : univ.filter ((G).Adj u) = nbr u.1 := by
    ext v; simp only [nbr, mem_filter, mem_univ, true_and, adjacent]
  rw [hs]
  have hcount : ∀ j, (nbr j).card = if j = 1 then 0 else 2 := by decide +kernel
  exact hcount _

theorem maxDeg_free : maxDeg G (free (chamber 1)) ≤ 2 := by
  unfold maxDeg
  apply Finset.sup_le
  intro u _
  rw [degree]
  split <;> decide

theorem chamber_zero_free : chamber 0 ⊆ free (chamber 1) := by decide +kernel
theorem chamber_two_free : chamber 2 ⊆ free (chamber 1) := by decide +kernel
theorem chambers_disjoint : Disjoint (chamber 0) (chamber 2) := by decide +kernel

private theorem free_set : free (chamber 1) = {(0,0),(0,1),(2,0),(2,1)} := by decide +kernel
private theorem left_set : chamber 0 = {(0,0),(0,1)} := by decide +kernel
private theorem right_set : chamber 2 = {(2,0),(2,1)} := by decide +kernel

private theorem sqrt_four : (√(2:ℝ)) ^ 4 = 4 := by
  rw [show (4:ℕ) = 2*2 by decide, pow_mul, Real.sq_sqrt (by norm_num)]
  norm_num

theorem row_bounds (p : ℕ) (w : ℝ) :
    (∀ u ∈ free (chamber 1), ∑ v ∈ free (chamber 1), influence G p w u v =
      Hw w * (4 * rp p + 8 * (rp p)^2)) ∧
    (∀ u ∈ chamber 0, ∑ v ∈ chamber 2, influence G p w u v =
      Hw w * (4 * rp p + 4 * (rp p)^2)) ∧
    (∀ v ∈ chamber 2, ∑ u ∈ chamber 0, influence G p w u v =
      Hw w * (4 * rp p + 4 * (rp p)^2)) := by
  rw [free_set,left_set,right_set]
  simp only [mem_insert, mem_singleton]
  refine ⟨?_,?_,?_⟩
  · rintro u (rfl|rfl|rfl|rfl) <;>
      norm_num [influence, adjacent, degree, sqrt_four, Real.sq_sqrt] <;> ring
  · rintro u (rfl|rfl) <;>
      norm_num [influence, adjacent, degree, sqrt_four, Real.sq_sqrt] <;> ring
  · rintro u (rfl|rfl) <;>
      norm_num [influence, adjacent, degree, sqrt_four, Real.sq_sqrt] <;> ring

end Sarkozy.RecordInduction.MiddleRow.FoldInfluence
