module

public import Supplement.WeilOddDegree

/-! An affine change of variable places two distinct roots at 0 and 1.
The quadratic character of the scaling factor has absolute value one. -/

@[expose] public section

namespace Sarkozy.Target

open Finset Labellings

variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p

/-- The affine coordinate with origin `a` and scale `c`. -/
def rootCoordinate (a c : K) (hc : c ≠ 0) : K ≃ K :=
  (Equiv.subRight a).trans (Equiv.mulRight₀ c hc)

theorem chiA_coordinate (a c : K) (hc : c ≠ 0) (S : Finset K) (x : K) :
    chiA p (S.map (rootCoordinate a c hc).toEmbedding) (rootCoordinate a c hc x) =
      (quadraticChar K c : ℝ)^S.card * chiA p S x := by
  have hdiff (y : K) : rootCoordinate a c hc x - rootCoordinate a c hc y = c * (x-y) := by
    change (x-a)*c - (y-a)*c = _
    ring
  simp [chiA, prod_map, hdiff, prod_mul_distrib, map_mul, map_pow]

theorem rootSum_coordinate (a c : K) (hc : c ≠ 0) (S : Finset K) :
    (rootSum (S.map (rootCoordinate a c hc).toEmbedding) : ℝ) =
      (quadraticChar K c : ℝ)^S.card * (rootSum S : ℝ) := by
  let e := rootCoordinate a c hc
  have he : ∑ x, chiA p (S.map e.toEmbedding) x =
      (quadraticChar K c : ℝ)^S.card * ∑ x, chiA p S x := by
    rw [← e.sum_comp (chiA p (S.map e.toEmbedding)), mul_sum]
    exact sum_congr rfl fun x _ => chiA_coordinate a c hc S x
  simpa [chiA, rootSum] using he

/-- Absolute root sums are invariant under simultaneous affine reparametrization. -/
theorem abs_rootSum_coordinate (a c : K) (hc : c ≠ 0) (S : Finset K) :
    |(rootSum (S.map (rootCoordinate a c hc).toEmbedding) : ℝ)| = |(rootSum S : ℝ)| := by
  have hone : |(quadraticChar K c : ℝ)| = 1 := by exact_mod_cast quadraticChar_abs_eq_one hc
  rw [rootSum_coordinate, abs_mul, abs_pow, hone, one_pow, one_mul]

/-- A nonsquare affine symmetry reverses the sign of an odd-degree root sum. -/
def HasNonsquareSymmetry (S : Finset K) : Prop :=
  ∃ (a c : K) (hc : c ≠ 0), quadraticChar K c = -1 ∧ S.map (rootCoordinate a c hc).toEmbedding = S

theorem rootSum_eq_zero_of_symmetry {S : Finset K} (hs : Odd S.card) (hsym : HasNonsquareSymmetry S) :
    (rootSum S : ℝ) = 0 := by
  obtain ⟨a, c, hc, hsign, hS⟩ := hsym
  have h := rootSum_coordinate a c hc S
  rw [hS, hsign, Int.cast_neg, Int.cast_one, hs.neg_one_pow, neg_one_mul] at h
  linarith

/-- For each set of size at least two an affine coordinate can be chosen with
both 0 and 1 among its roots. The same coordinate can be applied to other sets. -/
theorem exists_normalized_coordinate (S : Finset K) (hs : 2 ≤ S.card) :
    ∃ (a c : K) (hc : c ≠ 0), 0 ∈ S.map (rootCoordinate a c hc).toEmbedding ∧
      1 ∈ S.map (rootCoordinate a c hc).toEmbedding := by
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (by omega : 1 < S.card)
  have hba : b-a ≠ 0 := sub_ne_zero.mpr hab.symm
  refine ⟨a, (b-a)⁻¹, inv_ne_zero hba, mem_map.mpr ⟨a, ha, ?_⟩, mem_map.mpr ⟨b, hb, ?_⟩⟩
  · change (a-a)*(b-a)⁻¹ = 0
    simp
  · change (b-a)*(b-a)⁻¹ = 1
    exact mul_inv_cancel₀ hba

/-- The residual odd-degree Weil bound for split polynomials containing the two
fixed factors `X` and `X - 1` and admitting no sign-reversing affine symmetry. -/
def NormalizedOddDegreeWeil : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ S : Finset (ZMod p),
    0 ∈ S → 1 ∈ S → ¬HasNonsquareSymmetry S → Odd S.card → 3 ≤ S.card → (S.card : ℝ) < Real.sqrt p →
    |(rootSum S : ℝ)| ≤ ((S.card : ℝ) - 1) * Real.sqrt p

theorem NormalizedOddDegreeWeil.toOddDegreeWeil (h : NormalizedOddDegreeWeil) : OddDegreeWeil := by
  intro p hp hp2 S ho hs hq
  obtain ⟨a, c, hc, hzero, hone⟩ := exists_normalized_coordinate S (by omega)
  rw [← abs_rootSum_coordinate a c hc S]
  by_cases hsym : HasNonsquareSymmetry (S.map (rootCoordinate a c hc).toEmbedding)
  · rw [rootSum_eq_zero_of_symmetry (by simpa using ho) hsym, abs_zero]
    have hs' : 3 ≤ (S.card : ℝ) := by exact_mod_cast hs
    exact mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  · simpa using h p hp2 _ hzero hone hsym (by simpa using ho) (by simpa using hs) (by simpa using hq)

end Sarkozy.Target
