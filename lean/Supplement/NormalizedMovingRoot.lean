module

public import Supplement.MovingRootSquareMean
public import Supplement.NormalizedWeil
public import Sarkozy.SpectralD.OverlapPair

/-! Joint affine changes of variables preserve absolute twisted moments. This allows
two roots of the smaller trace set to be fixed before estimating the remaining twists. -/

@[expose] public section

namespace Sarkozy.Target.MovingTrace

open Finset Sarkozy.SecondOrder

variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p

/-- Under an affine coordinate change a trace acquires the sign associated to its
moving linear factor and its fixed factors. Its parity term has the same covariance. -/
theorem tau_coordinate (a c : K) (hc : c ≠ 0) (S : Finset K) (x : K) :
    tau p (S.map (rootCoordinate a c hc).toEmbedding) (rootCoordinate a c hc x) =
      (quadraticChar K c : ℝ)^(S.card+1) * tau p S x := by
  let e := rootCoordinate a c hc
  let k : ℝ := quadraticChar K c
  have hker (y : K) : kernel (e y) (e x) = k * kernel y x := by
    have hdiff : e y - e x = c * (y-x) := by change (y-a)*c-(x-a)*c = _; ring
    simp only [kernel, hdiff, map_mul, Int.cast_mul, k]
  have hraw : raw (chiA p (S.map e.toEmbedding)) (e x) = k^(S.card+1) * raw (chiA p S) x := by
    unfold raw
    rw [← e.sum_comp (fun y => chiA p (S.map e.toEmbedding) y * kernel y (e x)), mul_sum]
    apply sum_congr rfl
    intro y _
    rw [hker, chiA_coordinate, pow_succ]
    dsimp only [k]
    ring
  have hpar : parity (S.map e.toEmbedding) = k^(S.card+1) * parity S := by
    unfold parity
    rw [card_map]
    split_ifs with ho
    · obtain ⟨n, hn⟩ := ho
      have hdeg : S.card+1 = 2*(n+1) := by omega
      have hk : k^2 = 1 := by
        have h := quadraticChar_sq_one' hc
        rw [map_pow] at h
        dsimp only [k]
        exact_mod_cast h
      simp [hdeg, pow_mul, hk]
    · simp
  change tau p (S.map e.toEmbedding) (e x) = k^(S.card+1) * tau p S x
  rw [tau_raw, tau_raw, hraw, hpar]
  ring

private theorem abs_scalar_pow (c : K) (hc : c ≠ 0) (n : ℕ) :
    |(quadraticChar K c : ℝ)^n| = 1 := by
  have h : |(quadraticChar K c : ℝ)| = 1 := by exact_mod_cast Labellings.quadraticChar_abs_eq_one hc
  rw [abs_pow, h, one_pow]

theorem first_coordinate (a c : K) (hc : c ≠ 0) (S A : Finset K) :
    First (S.map (rootCoordinate a c hc).toEmbedding) (A.map (rootCoordinate a c hc).toEmbedding) ↔
      First S A := by
  let e := rootCoordinate a c hc
  let k : ℝ := quadraticChar K c
  have hsum : ∑ x, chiA p (A.map e.toEmbedding) x * tau p (S.map e.toEmbedding) x =
      (k^A.card * k^(S.card+1)) * ∑ x, chiA p A x * tau p S x := by
    rw [← e.sum_comp (fun x => chiA p (A.map e.toEmbedding) x * tau p (S.map e.toEmbedding) x), mul_sum]
    apply sum_congr rfl
    intro x _
    rw [tau_coordinate, chiA_coordinate]
    dsimp only [k]
    ring
  simp only [First, card_map]
  change |1/(p:ℝ) * (∑ x, chiA p (A.map e.toEmbedding) x * tau p (S.map e.toEmbedding) x)| ≤ _ ↔ _
  rw [hsum, abs_mul, abs_mul, abs_mul, abs_scalar_pow c hc, abs_scalar_pow c hc, one_mul, one_mul, ← abs_mul]

theorem second_coordinate (a c : K) (hc : c ≠ 0) (S T A : Finset K) (ha : A.Nonempty) :
    Second (S.map (rootCoordinate a c hc).toEmbedding) (T.map (rootCoordinate a c hc).toEmbedding)
      (A.map (rootCoordinate a c hc).toEmbedding) ↔ Second S T A := by
  let e := rootCoordinate a c hc
  let k : ℝ := quadraticChar K c
  have hsum : ∑ x, chiA p (A.map e.toEmbedding) x * tau p (S.map e.toEmbedding) x * tau p (T.map e.toEmbedding) x =
      ((k^A.card * k^(S.card+1)) * k^(T.card+1)) * ∑ x, chiA p A x * tau p S x * tau p T x := by
    rw [← e.sum_comp (fun x => chiA p (A.map e.toEmbedding) x * tau p (S.map e.toEmbedding) x *
      tau p (T.map e.toEmbedding) x), mul_sum]
    apply sum_congr rfl
    intro x _
    rw [tau_coordinate, tau_coordinate, chiA_coordinate]
    dsimp only [k]
    ring
  have ham : (A.map (rootCoordinate a c hc).toEmbedding).Nonempty := ha.map
  simp only [Second, card_map, ha.ne_empty, ham.ne_empty, and_false, ↓reduceIte, sub_zero]
  change |1/(p:ℝ) * (∑ x, chiA p (A.map e.toEmbedding) x * tau p (S.map e.toEmbedding) x * tau p (T.map e.toEmbedding) x)| ≤ _ ↔ _
  rw [hsum, abs_mul, abs_mul, abs_mul, abs_mul, abs_scalar_pow c hc, abs_scalar_pow c hc,
    abs_scalar_pow c hc, one_mul, one_mul, one_mul, ← abs_mul]

theorem second_swap (S T A : Finset K) : Second S T A ↔ Second T S A := by
  unfold Second
  simp only [mul_right_comm (chiA p A _) (tau p S _) (tau p T _), eq_comm (a := S), add_comm (S.card:ℝ) T.card,
    mul_right_comm _ (gam S.card:ℝ) (gam T.card), mul_right_comm _ (S.card:ℝ) (T.card:ℝ)]

/-- For primes 3 modulo 4 the moving kernel is skew-symmetric. -/
theorem sum_mul_raw_self (hp3 : p % 4 = 3) (f : K → ℝ) : ∑ x, f x * raw f x = 0 := by
  have hswap (x y : K) : kernel y x = -kernel x y :=
    SpectralD.Overlap.chiRe_swap (by omega) hp3 y x
  have h : (∑ x, f x * raw f x) = -(∑ x, f x * raw f x) := by
    simp only [raw, mul_sum, ← sum_neg_distrib]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [hswap x y]; ring
  linarith

/-- In the equal-set first moment, only the bounded parity correction remains
at primes 3 modulo 4. -/
theorem first_self (hp3 : p % 4 = 3) (S : Finset K) (hs : 2 ≤ S.card) : First S S := by
  have hsum : ∑ x, chiA p S x * tau p S x = (∑ x, chiA p S x) * parity S / p := by
    have hpoint (x : K) : chiA p S x * tau p S x =
        (chiA p S x * raw (chiA p S) x + chiA p S x * parity S) / p := by rw [tau_raw]; ring
    simp_rw [hpoint]
    rw [← sum_div, sum_add_distrib, sum_mul_raw_self hp3, zero_add, ← sum_mul]
  have hpar : |parity S| ≤ 1 := by unfold parity; split_ifs <;> norm_num
  have hchi : |∑ x, chiA p S x| ≤ (p:ℝ) := by
    apply (abs_sum_le_sum_abs _ _).trans
    simpa [ZMod.card] using sum_le_sum (s := univ) fun x _ => abs_chiA_le_one S x
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast ‹Fact p.Prime›.out.pos
  have htotal : |(∑ x, chiA p S x) * parity S / p| ≤ 1 := by
    rw [abs_div, abs_mul, abs_of_pos hp0, div_le_iff₀ hp0, one_mul]
    simpa using mul_le_mul hchi hpar (abs_nonneg _) hp0.le
  have hg : 2 ≤ (gam S.card : ℝ) := by exact_mod_cast (show 2 ≤ 2*(S.card/2) by omega)
  have hs' : 2 ≤ (S.card:ℝ) := by exact_mod_cast hs
  simp only [First, hsum, abs_mul (1/(p:ℝ)), abs_of_pos (by positivity : 0 < 1/(p:ℝ)),
    div_pow, one_pow, Real.sq_sqrt hp0.le]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hmain := mul_le_mul (show 1 ≤ (S.card:ℝ)+S.card-1 by linarith) hg (by norm_num) (by linarith)
  have herr : 0 ≤ 1 / Real.sqrt (p:ℝ) * (S.card + S.card) * S.card := by positivity
  linarith only [htotal, hmain, herr]

/-- The residual twisted estimates in normalized coordinates, with the trace of
smaller degree first in the two-trace inequality. -/
structure NormalizedTwistedMoments : Prop where
  second : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ S T A : Finset (ZMod p),
    0 ∈ S → 1 ∈ S → 2 ≤ S.card → S.card ≤ T.card → A.Nonempty →
    ((S.card : ℝ) + T.card + A.card - 1) * gam S.card * gam T.card + 1 < Real.sqrt p →
    Second S T A
  first : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ S A : Finset (ZMod p),
    0 ∈ S → 1 ∈ S → 2 ≤ S.card → 2 ≤ A.card → (p % 4 ≠ 3 ∨ S ≠ A) →
    ((S.card : ℝ) + A.card - 1) * gam S.card < Real.sqrt p → First S A

theorem NormalizedTwistedMoments.toSmallConductorMoments (H : NormalizedTwistedMoments) :
    SmallConductorMoments := by
  constructor
  · intro p hp hp2 S T A hs ht ha hsmall
    have ordered (U V : Finset (ZMod p)) (hu : 2 ≤ U.card) (huv : U.card ≤ V.card)
        (h : ((U.card : ℝ) + V.card + A.card - 1) * gam U.card * gam V.card + 1 < Real.sqrt p) :
        Second U V A := by
      obtain ⟨a, c, hc, h0, h1⟩ := exists_normalized_coordinate U hu
      let e := (rootCoordinate a c hc).toEmbedding
      exact (second_coordinate a c hc U V A ha).mp (H.second p hp2 _ (V.map e) (A.map e)
        h0 h1 (by simpa using hu) (by simpa using huv) (ha.map) (by simpa using h))
    rcases le_total S.card T.card with h | h
    · exact ordered S T hs h hsmall
    · apply (second_swap S T A).mpr (ordered T S ht h ?_)
      simpa only [add_comm (T.card:ℝ) S.card, mul_right_comm _ (gam T.card:ℝ) (gam S.card)] using hsmall
  · intro p hp hp2 S A hs ha hsmall
    obtain ⟨a, c, hc, h0, h1⟩ := exists_normalized_coordinate S hs
    by_cases heq : p % 4 = 3 ∧ S = A
    · obtain ⟨hp3, rfl⟩ := heq
      exact first_self hp3 S hs
    · have hdistinct : p % 4 ≠ 3 ∨ S.map (rootCoordinate a c hc).toEmbedding ≠
          A.map (rootCoordinate a c hc).toEmbedding := by
          rcases eq_or_ne (p % 4) 3 with hp3 | h
          · exact Or.inr (fun hm => heq ⟨hp3, Finset.map_injective _ hm⟩)
          · exact Or.inl h
      exact (first_coordinate a c hc S A).mp (H.first p hp2 _ _ h0 h1 (by simpa using hs)
        (by simpa using ha) hdistinct (by simpa using hsmall))

theorem NormalizedTwistedMoments.toTwistedMoments (H : NormalizedTwistedMoments) : TwistedMoments :=
  H.toSmallConductorMoments.toTwistedMoments

end Sarkozy.Target.MovingTrace
