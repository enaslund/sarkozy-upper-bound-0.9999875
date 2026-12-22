module

public import Supplement.NormalizedMovingRoot

/-! A simultaneous affine symmetry can force a twisted moving-root moment
to vanish. In the second moment the symmetry may exchange the two trace
sets. The sign counts one moving factor per trace in addition to the fixed
roots of the traces and the twist. -/
@[expose] public section

namespace Sarkozy.Target.MovingTrace

open Finset Sarkozy.Labellings

variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p

def CommonNonsquareSymmetry (sets : List (Finset K)) : Prop :=
  ∃ (a c : K) (hc : c ≠ 0), quadraticChar K c = -1 ∧
    ∀ U ∈ sets, U.map (rootCoordinate a c hc).toEmbedding = U

/-- A nonsquare affine map preserves the twist and either fixes the two trace
sets individually or exchanges them. -/
def TracePairNonsquareSymmetry (S T A : Finset K) : Prop :=
  ∃ (a c : K) (hc : c ≠ 0), quadraticChar K c = -1 ∧
    let e := (rootCoordinate a c hc).toEmbedding
    A.map e = A ∧ ((S.map e = S ∧ T.map e = T) ∨ (S.map e = T ∧ T.map e = S))

private theorem sum_zero (e : K ≃ K) (f : K → ℝ) (h : ∀ x, f (e x) = -f x) :
    ∑ x, f x = 0 := by
  have hs := e.sum_comp f
  simp_rw [h] at hs
  rw [sum_neg_distrib] at hs
  linarith

theorem first_sum_zero {S A : Finset K} (hs : CommonNonsquareSymmetry [S,A])
    (ho : Odd (A.card + (S.card+1))) : ∑ x, chiA p A x * tau p S x = 0 := by
  obtain ⟨a,c,hc,hn,H⟩ := hs
  apply sum_zero (rootCoordinate a c hc) (fun x => chiA p A x * tau p S x)
  intro x
  have hA := chiA_coordinate a c hc A x
  have hS := tau_coordinate a c hc S x
  rw [H A (by simp),hn] at hA
  rw [H S (by simp),hn] at hS
  rw [hA,hS,mul_mul_mul_comm,← pow_add]
  simp [ho.neg_one_pow]

theorem second_sum_zero_of_trace_pair {S T A : Finset K} (hs : TracePairNonsquareSymmetry S T A)
    (ho : Odd ((A.card + (S.card+1)) + (T.card+1))) :
    ∑ x, chiA p A x * tau p S x * tau p T x = 0 := by
  obtain ⟨a,c,hc,hn,ha,images⟩ := hs
  let e := rootCoordinate a c hc
  have hprod (y : K) : tau p (S.map e.toEmbedding) y * tau p (T.map e.toEmbedding) y =
      tau p S y * tau p T y := by
    rcases images with ⟨hS,hT⟩ | ⟨hS,hT⟩
    · rw [hS,hT]
    · rw [hS,hT,mul_comm]
  apply sum_zero e (fun x => chiA p A x * tau p S x * tau p T x)
  intro x
  have hA := chiA_coordinate a c hc A x
  have hS := tau_coordinate a c hc S x
  have hT := tau_coordinate a c hc T x
  rw [ha,hn] at hA
  rw [hn] at hS hT
  calc
    _ = chiA p A (e x) * (tau p (S.map e.toEmbedding) (e x) * tau p (T.map e.toEmbedding) (e x)) := by
      rw [hprod, ← mul_assoc]
    _ = ((-1:ℝ)^A.card * (-1)^(S.card+1) * (-1)^(T.card+1)) *
        (chiA p A x * tau p S x * tau p T x) := by
      rw [hA,hS,hT]
      push_cast
      ring
    _ = _ := by rw [← pow_add, ← pow_add, ho.neg_one_pow, neg_one_mul]

theorem second_sum_zero {S T A : Finset K} (hs : CommonNonsquareSymmetry [S,T,A])
    (ho : Odd ((A.card + (S.card+1)) + (T.card+1))) :
    ∑ x, chiA p A x * tau p S x * tau p T x = 0 := by
  obtain ⟨a,c,hc,hn,H⟩ := hs
  exact second_sum_zero_of_trace_pair
    ⟨a,c,hc,hn,H A (by simp),Or.inl ⟨H S (by simp),H T (by simp)⟩⟩ ho

private theorem first_bound_of_zero {S A : Finset K} (hS : 2 ≤ S.card)
    (h : ∑ x, chiA p A x * tau p S x = 0) : First S A := by
  have hc : 2 ≤ (S.card : ℝ) := by exact_mod_cast hS
  have hd : 0 ≤ (S.card : ℝ) + A.card - 1 := by linarith [Nat.cast_nonneg (α := ℝ) A.card]
  simp only [First,h,mul_zero,abs_zero]
  positivity

private theorem second_bound_of_zero {S T A : Finset K} (hS : 2 ≤ S.card) (hA : A.Nonempty)
    (h : ∑ x, chiA p A x * tau p S x * tau p T x = 0) : Second S T A := by
  have hc : 2 ≤ (S.card : ℝ) := by exact_mod_cast hS
  have hd : 0 ≤ (S.card : ℝ) + T.card + A.card - 1 := by
    linarith [Nat.cast_nonneg (α := ℝ) T.card,Nat.cast_nonneg (α := ℝ) A.card]
  simp only [Second,h,hA.ne_empty,and_false,↓reduceIte,mul_zero,sub_zero,abs_zero]
  positivity

/-- The residual estimates exclude tuples on which a shared nonsquare affine
symmetry reverses the complete summand. -/
structure ResidualTwistedMoments : Prop where
  second : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ S T A : Finset (ZMod p),
    0 ∈ S → 1 ∈ S → 2 ≤ S.card → S.card ≤ T.card → A.Nonempty →
    ((S.card : ℝ) + T.card + A.card - 1) * gam S.card * gam T.card + 1 < Real.sqrt p →
    ¬(TracePairNonsquareSymmetry S T A ∧ Odd ((A.card + (S.card+1)) + (T.card+1))) → Second S T A
  first : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ S A : Finset (ZMod p),
    0 ∈ S → 1 ∈ S → 2 ≤ S.card → 2 ≤ A.card → (p % 4 ≠ 3 ∨ S ≠ A) →
    ((S.card : ℝ) + A.card - 1) * gam S.card < Real.sqrt p →
    ¬(CommonNonsquareSymmetry [S,A] ∧ Odd (A.card + (S.card+1))) → First S A

theorem ResidualTwistedMoments.toNormalized (M : ResidualTwistedMoments) : NormalizedTwistedMoments := by
  constructor
  · intro p hp hp2 S T A h0 h1 hS hT hA hsmall
    by_cases hz : TracePairNonsquareSymmetry S T A ∧ Odd ((A.card + (S.card+1)) + (T.card+1))
    · exact second_bound_of_zero hS hA (second_sum_zero_of_trace_pair hz.1 hz.2)
    · exact M.second p hp2 S T A h0 h1 hS hT hA hsmall hz
  · intro p hp hp2 S A h0 h1 hS hA hne hsmall
    by_cases hz : CommonNonsquareSymmetry [S,A] ∧ Odd (A.card + (S.card+1))
    · exact first_bound_of_zero hS (first_sum_zero hz.1 hz.2)
    · exact M.first p hp2 S A h0 h1 hS hA hne hsmall hz

end Sarkozy.Target.MovingTrace
