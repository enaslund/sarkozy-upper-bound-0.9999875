module

public import Supplement.SelectedMovingSymmetry

/-! Reflection about (1/2) gives sign-reversing tuples inside the
small-conductor ranges for both moving-root moment estimates. -/

@[expose] public section

namespace Sarkozy.Target.MovingTrace

open Finset

variable {p : ℕ} [Fact p.Prime]

private theorem neg_one_nonsquare (hp3 : p % 4 = 3) : quadraticChar (ZMod p) (-1) = -1 := by
  have hp2 : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  exact (quadraticChar_neg_one hp2).trans (by rw [ZMod.card, ZMod.χ₄_nat_three_mod_four hp3])

/-- At primes congruent to three modulo four, simultaneous invariance under
`x ↦ 1-x` provides a nonsquare affine symmetry of every set in the list. -/
theorem reflection_symmetry (hp3 : p % 4 = 3) {sets : List (Finset (ZMod p))}
    (h : ∀ U ∈ sets, ∀ x ∈ U, 1 - x ∈ U) : CommonNonsquareSymmetry sets := by
  have hn : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr (one_ne_zero : (1 : ZMod p) ≠ 0)
  refine ⟨1, -1, hn, neg_one_nonsquare hp3, ?_⟩
  have he (x : ZMod p) : rootCoordinate 1 (-1) hn x = 1 - x := by
    change (x - 1) * (-1) = _
    exact (mul_neg_one (x-1)).trans (neg_sub _ _)
  intro U hU
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
    change rootCoordinate 1 (-1) hn y ∈ U
    rw [he]
    exact h U hU y hy
  · intro hx
    refine mem_map.mpr ⟨1 - x, h U hU x hx, ?_⟩
    change rootCoordinate 1 (-1) hn (1 - x) = x
    rw [he]
    ring

private theorem pair_closed {u v : ZMod p} (huv : u + v = 1)
    (x : ZMod p) (hx : x ∈ ({u,v} : Finset (ZMod p))) : 1 - x ∈ ({u,v} : Finset (ZMod p)) := by
  simp only [mem_insert, mem_singleton] at hx ⊢
  rcases hx with rfl | rfl
  · exact Or.inr (by linear_combination -huv)
  · exact Or.inl (by linear_combination -huv)

/-- An affine map preserving the set `{0,1}` and its singleton `{0}` fixes
both points, so its multiplier is one. -/
private theorem no_common_symmetry_at_zero (T : Finset (ZMod p)) :
    ¬CommonNonsquareSymmetry [({0,1} : Finset (ZMod p)),T,{0}] := by
  rintro ⟨a,c,hc,hn,H⟩
  let e := rootCoordinate a c hc
  have hS := H ({0,1} : Finset (ZMod p)) (by simp)
  have hA := H ({0} : Finset (ZMod p)) (by simp)
  have h0 : e 0 = 0 := by simpa only [map_singleton,singleton_inj,Equiv.coe_toEmbedding] using hA
  have h1mem : e 1 ∈ ({0,1} : Finset (ZMod p)) := by
    rw [← hS]
    exact mem_map.mpr ⟨1,by simp,rfl⟩
  have h1ne : e 1 ≠ 0 := fun h => (one_ne_zero : (1 : ZMod p) ≠ 0) (e.injective (h.trans h0.symm))
  have h1 : e 1 = 1 := by simpa [h1ne] using h1mem
  have hd : e 1 - e 0 = c := by change (1-a)*c-(0-a)*c = c; ring
  rw [h1,h0] at hd
  have hc1 : c = 1 := hd.symm.trans (sub_zero (1 : ZMod p))
  have hone : quadraticChar (ZMod p) c = 1 := hc1 ▸ map_one _
  exact (by decide : (-1 : ℤ) ≠ 1) (hn.symm.trans hone)

section

local instance : Fact (Nat.Prime 43) := ⟨by decide +kernel⟩
local notation "S₄₃" => ({0,1} : Finset (ZMod 43))
local notation "A₄₃" => ({-1,2} : Finset (ZMod 43))

/-- A distinct two-element twist at `p = 43` meets the former first-moment
conditions, including the strict cutoff `6 < √43`. Its sum vanishes. -/
theorem reflection_first_43 :
    (0 ∈ S₄₃ ∧ 1 ∈ S₄₃ ∧ (S₄₃).card = 2 ∧ (A₄₃).card = 2 ∧ S₄₃ ≠ A₄₃) ∧
    (((S₄₃).card : ℝ) + (A₄₃).card - 1) * gam (S₄₃).card < Real.sqrt 43 ∧
    (CommonNonsquareSymmetry [S₄₃,A₄₃] ∧ Odd ((A₄₃).card + ((S₄₃).card+1))) ∧
    ∑ x, chiA 43 A₄₃ x * tau 43 S₄₃ x = 0 := by
  have hs : (S₄₃).card = 2 := by decide +kernel
  have ha : (A₄₃).card = 2 := by decide +kernel
  have hsym : CommonNonsquareSymmetry [S₄₃,A₄₃] := by
    apply reflection_symmetry (by decide)
    intro U hU x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hU
    rcases hU with rfl | rfl <;> exact pair_closed (by decide +kernel) x hx
  have ho : Odd ((A₄₃).card + ((S₄₃).card+1)) := by rw [hs, ha]; decide
  refine ⟨by decide +kernel, ?_, ⟨hsym,ho⟩, first_sum_zero hsym ho⟩
  rw [hs, ha]
  exact (Real.lt_sqrt (by norm_num [gam])).mpr (by norm_num [gam])

end

section

local instance : Fact (Nat.Prime 379) := ⟨by decide +kernel⟩
local notation "S₃₇₉" => ({0,1} : Finset (ZMod 379))
local notation "A₃₇₉" => ({1/2} : Finset (ZMod 379))

/-- Equal traces twisted by their midpoint at `p = 379` meet the former
second-moment conditions, including `17 < √379`. The twist is nonempty
and its signed square moment vanishes. -/
theorem reflection_second_379 :
    (0 ∈ S₃₇₉ ∧ 1 ∈ S₃₇₉ ∧ (S₃₇₉).card = 2 ∧ (A₃₇₉).Nonempty) ∧
    (((S₃₇₉).card : ℝ) + (S₃₇₉).card + (A₃₇₉).card - 1) * gam (S₃₇₉).card * gam (S₃₇₉).card + 1 <
      Real.sqrt 379 ∧
    (CommonNonsquareSymmetry [S₃₇₉,S₃₇₉,A₃₇₉] ∧
      Odd (((A₃₇₉).card + ((S₃₇₉).card+1)) + ((S₃₇₉).card+1))) ∧
    ∑ x, chiA 379 A₃₇₉ x * tau 379 S₃₇₉ x * tau 379 S₃₇₉ x = 0 := by
  have hs : (S₃₇₉).card = 2 := by decide +kernel
  have ha : (A₃₇₉).card = 1 := card_singleton _
  have hsym : CommonNonsquareSymmetry [S₃₇₉,S₃₇₉,A₃₇₉] := by
    apply reflection_symmetry (by decide)
    intro U hU x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false, ← or_assoc, or_self] at hU
    rcases hU with rfl | rfl
    · exact pair_closed (by decide +kernel) x hx
    · simp only [mem_singleton] at hx ⊢
      rw [hx]
      decide +kernel
  have ho : Odd (((A₃₇₉).card + ((S₃₇₉).card+1)) + ((S₃₇₉).card+1)) := by rw [hs, ha]; decide
  refine ⟨by decide +kernel, ?_, ⟨hsym,ho⟩, second_sum_zero hsym ho⟩
  rw [hs, ha]
  exact (Real.lt_sqrt (by norm_num [gam])).mpr (by norm_num [gam])

local notation "T₃₇₉" => ({0,-1} : Finset (ZMod 379))
local notation "Z₃₇₉" => ({0} : Finset (ZMod 379))

/-- For `S={0,1}`, `T={0,-1}` and `A={0}`, negation exchanges the trace
sets. This tuple meets the strict conductor cutoff and admits no nonsquare
affine map fixing all three sets separately. -/
theorem reflection_exchange_379 :
    (0 ∈ S₃₇₉ ∧ 1 ∈ S₃₇₉ ∧ (S₃₇₉).card = 2 ∧ (T₃₇₉).card = 2 ∧ (Z₃₇₉).Nonempty) ∧
    (((S₃₇₉).card : ℝ) + (T₃₇₉).card + (Z₃₇₉).card - 1) * gam (S₃₇₉).card * gam (T₃₇₉).card + 1 <
      Real.sqrt 379 ∧
    ¬CommonNonsquareSymmetry [S₃₇₉,T₃₇₉,Z₃₇₉] ∧ TracePairNonsquareSymmetry S₃₇₉ T₃₇₉ Z₃₇₉ ∧
    Odd (((Z₃₇₉).card + ((S₃₇₉).card+1)) + ((T₃₇₉).card+1)) ∧
    ∑ x, chiA 379 Z₃₇₉ x * tau 379 S₃₇₉ x * tau 379 T₃₇₉ x = 0 := by
  have hs : (S₃₇₉).card = 2 := by decide +kernel
  have ht : (T₃₇₉).card = 2 := by decide +kernel
  have ha : (Z₃₇₉).card = 1 := card_singleton _
  have hsym : TracePairNonsquareSymmetry S₃₇₉ T₃₇₉ Z₃₇₉ := by
    refine ⟨0,-1,by decide +kernel,neg_one_nonsquare (by decide),?_,Or.inr ⟨?_,?_⟩⟩ <;> decide +kernel
  have ho : Odd (((Z₃₇₉).card + ((S₃₇₉).card+1)) + ((T₃₇₉).card+1)) := by rw [hs,ht,ha]; decide
  refine ⟨by decide +kernel, ?_, no_common_symmetry_at_zero _, hsym, ho, second_sum_zero_of_trace_pair hsym ho⟩
  rw [hs,ht,ha]
  exact (Real.lt_sqrt (by norm_num [gam])).mpr (by norm_num [gam])

end

end Sarkozy.Target.MovingTrace
