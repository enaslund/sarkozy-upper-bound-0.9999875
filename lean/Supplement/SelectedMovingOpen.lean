module

public import Supplement.SelectedMovingSymmetry

/-! Passage from traces on the smooth locus to both complete moving-root
moments in §15. At a twisting root the summand is zero. The other omitted
terms are bounded using the elementary Weil estimate on the physical trace. -/

@[expose] public section

namespace Sarkozy.Target.MovingTrace

open Finset Sarkozy.SecondOrder

variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p

private theorem punctures (D A : Finset K) (f : K → ℝ) (c : ℝ)
    (zero : ∀ x ∈ A, f x = 0) (bound : ∀ x ∈ D, |f x| ≤ c) :
    |∑ x, f x| ≤ |∑ x ∈ (D ∪ A)ᶜ, f x| + D.card * c := by
  have hu : ∑ x ∈ D ∪ A, f x = ∑ x ∈ D, f x :=
    (sum_subset subset_union_left (fun x hx hn => zero x ((mem_union.mp hx).resolve_left hn))).symm
  have hd : |∑ x ∈ D, f x| ≤ D.card*c := by
    apply (abs_sum_le_sum_abs _ _).trans
    simpa using sum_le_sum bound
  rw [← sum_add_sum_compl (D ∪ A) f,hu]
  exact (abs_add_le ..).trans (by linarith)

def OpenFirst (S A : Finset K) : Prop :=
  |∑ x ∈ (S ∪ A)ᶜ, chiA p A x * tau p S x| ≤ (((S ∪ A).card : ℝ)-1)*gam S.card

def OpenSecond (S T A : Finset K) : Prop :=
  |∑ x ∈ (S ∪ T ∪ A)ᶜ, chiA p A x * tau p S x * tau p T x| ≤
    ((((S ∪ T ∪ A).card : ℝ)-1)*gam S.card*gam T.card) * (1/Real.sqrt p)

private theorem abs_one_trace (w : Weil) (hp : p ≠ 2) (S A : Finset K) (hs : 2 ≤ S.card) (x : K) :
    |chiA p A x * tau p S x| ≤ S.card * (1/Real.sqrt p) := by
  rw [abs_mul]
  simpa using mul_le_mul (abs_chiA_le_one A x) (abs_tau_le w hp S hs x)
    (abs_nonneg _) zero_le_one

theorem OpenFirst.complete {S A : Finset K} (h : OpenFirst S A) (w : Weil) (hp : p ≠ 2)
    (hs : 2 ≤ S.card) : First S A := by
  let r : ℝ := 1/Real.sqrt p
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hr2 : 1/(p:ℝ) = r^2 := by simp [r,one_div,inv_pow,Real.sq_sqrt (Nat.cast_nonneg p)]
  have hc : ((S ∪ A).card : ℝ) ≤ S.card + A.card := by exact_mod_cast card_union_le S A
  have hmain := (show |∑ x ∈ (S ∪ A)ᶜ, chiA p A x * tau p S x| ≤ _ from h).trans
    (mul_le_mul_of_nonneg_right (sub_le_sub_right hc 1) (Nat.cast_nonneg (α := ℝ) (gam S.card)))
  have hsum := punctures S A (fun x => chiA p A x * tau p S x) (S.card*r)
    (fun x hx => by simp [chiA,prod_eq_zero hx (sub_self x)]) (fun x _ => abs_one_trace w hp S A hs x)
  change |1/(p:ℝ)*_| ≤ r^2 * _
  rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 1/p),hr2]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg r)
  have hrem : 0 ≤ r * A.card * S.card := by positivity
  linarith only [hsum,hmain,hrem]

theorem OpenSecond.complete {S T A : Finset K} (h : OpenSecond S T A) (w : Weil) (hp : p ≠ 2)
    (hs : 2 ≤ S.card) (ht : 2 ≤ T.card) (ha : A.Nonempty) : Second S T A := by
  let r : ℝ := 1/Real.sqrt p
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hr2 : 1/(p:ℝ) = r^2 := by simp [r,one_div,inv_pow,Real.sq_sqrt (Nat.cast_nonneg p)]
  have hc : ((S ∪ T).card : ℝ) ≤ S.card + T.card := by exact_mod_cast card_union_le S T
  have hu : ((S ∪ T ∪ A).card : ℝ) ≤ S.card + T.card + A.card := by
    exact_mod_cast (card_union_le (S ∪ T) A).trans (Nat.add_le_add_right (card_union_le S T) _)
  have hmain := (show |∑ x ∈ (S ∪ T ∪ A)ᶜ, chiA p A x * tau p S x * tau p T x| ≤ _ from h).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (sub_le_sub_right hu 1) (Nat.cast_nonneg (gam S.card)))
        (Nat.cast_nonneg (gam T.card))) hr)
  have hsum := punctures (S ∪ T) A (fun x => chiA p A x * tau p S x * tau p T x)
    ((S.card*r)*(T.card*r)) (fun x hx => by simp [chiA,prod_eq_zero hx (sub_self x)])
    (fun x _ => by
      rw [abs_mul]
      exact mul_le_mul (abs_one_trace w hp S A hs x)
        (abs_tau_le w hp T ht x) (abs_nonneg _) (by positivity))
  have hd := mul_le_mul_of_nonneg_right (hc.trans (le_add_of_nonneg_right (Nat.cast_nonneg A.card)))
    (show 0 ≤ ((S.card:ℝ)*r)*(T.card*r) by positivity)
  simp only [Second,ha.ne_empty,and_false,↓reduceIte,sub_zero,abs_mul,hr2,abs_of_nonneg (sq_nonneg r)]
  change r^2 * _ ≤ r^3 * _
  calc
    _ ≤ r^2 * ((((S.card:ℝ)+T.card+A.card-1)*gam S.card*gam T.card)*r +
        ((S.card:ℝ)+T.card+A.card)*((S.card*r)*(T.card*r))) :=
      mul_le_mul_of_nonneg_left (hsum.trans (add_le_add hmain hd)) (sq_nonneg r)
    _ ≤ _ := by nlinarith only [pow_nonneg hr 3]

end Sarkozy.Target.MovingTrace
