module

public import Sarkozy.SecondOrder.WeightedStarsMean

/-! For the squarefree split polynomials in the paper, the even degrees reduce
by inversion at one root to odd degree. Large root sets satisfy the requested
estimate by counting the nonzero summands. -/

@[expose] public section

namespace Sarkozy.Target

open Finset Labellings

/-- The odd-degree estimates left after the elementary cases of the Weil bound. -/
def OddDegreeWeil : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ S : Finset (ZMod p),
    Odd S.card → 3 ≤ S.card → (S.card : ℝ) < Real.sqrt p →
    |(rootSum S : ℝ)| ≤ ((S.card : ℝ) - 1) * Real.sqrt p

variable {p : ℕ} [hp : Fact p.Prime]

theorem abs_chiA_le_one (S : Finset (ZMod p)) (x : ZMod p) : |chiA p S x| ≤ 1 := by
  unfold chiA
  rcases quadraticChar_isQuadratic (ZMod p) (∏ a ∈ S, (x-a)) with h | h | h <;> rw [h] <;> norm_num

theorem abs_rootSum_le_complement (S : Finset (ZMod p)) : |(rootSum S : ℝ)| ≤ (p : ℝ) - S.card := by
  have hzero (x : ZMod p) (hx : x ∈ S) : chiA p S x = 0 := by
    simp [chiA, prod_eq_zero hx (sub_self x)]
  calc
    |(rootSum S : ℝ)| = |∑ x, chiA p S x| := by simp [rootSum, chiA]
    _ = |∑ x ∈ Sᶜ, chiA p S x| := by
      rw [← sum_add_sum_compl S (chiA p S)]
      simp [sum_eq_zero (fun x hx => hzero x hx)]
    _ ≤ ∑ x ∈ Sᶜ, |chiA p S x| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ Sᶜ, (1 : ℝ) := sum_le_sum fun x _ => abs_chiA_le_one S x
    _ = (p : ℝ) - S.card := by
      have h : S.card ≤ p := by simpa [ZMod.card] using S.card_le_univ
      simp [card_compl, ZMod.card, Nat.cast_sub h]

theorem OddDegreeWeil.toWeil (h : OddDegreeWeil) : Weil := by
  intro p hp hp2 S hS
  change |(rootSum S : ℝ)| ≤ _
  have hp1 : 1 ≤ Real.sqrt (p : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hp.out.one_le)
  have oddCase (T : Finset (ZMod p)) (hT : Odd T.card) :
      |(rootSum T : ℝ)| ≤ ((T.card : ℝ)-1) * Real.sqrt p := by
    by_cases hsmall : (T.card : ℝ) < Real.sqrt p
    · by_cases hone : T.card = 1
      · obtain ⟨a, rfl⟩ := card_eq_one.mp hone
        simp [rootSum_singleton (by rwa [ZMod.ringChar_zmod_n] : ringChar (ZMod p) ≠ 2)]
      · exact h p hp2 T hT (by obtain ⟨k,hk⟩ := hT; omega) hsmall
    · apply (abs_rootSum_le_complement T).trans
      have hcomp := mul_nonneg (sub_nonneg.mpr (le_of_not_gt hsmall))
        (show 0 ≤ Real.sqrt (p:ℝ) + 1 by positivity)
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg p : (0:ℝ) ≤ p)]
  rcases Nat.even_or_odd S.card with he | ho
  · obtain ⟨a, ha⟩ := hS
    obtain ⟨hid, hcard⟩ := rootSum_even_add_one ha he
    let T := (S.erase a).image fun b => (b-a)⁻¹
    change T.card = S.card - 1 at hcard
    have hpos := card_pos.mpr (show S.Nonempty from ⟨a, ha⟩)
    have ht : Odd T.card := by obtain ⟨k,hk⟩ := he; exact ⟨k-1, by omega⟩
    have ht' : (T.card : ℝ) = S.card - 1 := by
      rw [hcard, Nat.cast_sub (by omega)]
      norm_num
    have hid' : (rootSum S : ℝ) + 1 =
        (quadraticChar (ZMod p) (∏ b ∈ S.erase a, (a-b)) : ℝ) * (rootSum T : ℝ) := by exact_mod_cast hid
    have hne := prod_ne_zero_iff.mpr (fun b (hb : b ∈ S.erase a) => sub_ne_zero.mpr (ne_of_mem_erase hb).symm)
    have hc : |(quadraticChar (ZMod p) (∏ b ∈ S.erase a, (a-b)) : ℝ)| = 1 := by
      exact_mod_cast quadraticChar_abs_eq_one hne
    have hb := oddCase T ht
    rw [ht'] at hb
    have hab : |(rootSum S : ℝ)+1| = |(rootSum T : ℝ)| := by rw [hid', abs_mul, hc, one_mul]
    have htri := abs_sub ((rootSum S : ℝ)+1) 1
    rw [add_sub_cancel_right, abs_one, hab] at htri
    linarith
  · exact oddCase S ho

end Sarkozy.Target
