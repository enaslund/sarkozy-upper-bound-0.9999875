module

public import Supplement.SelectedTameTheory

/-! The two-variable character sum of §15, including the parity correction,
the sharper estimate for a repeated root, and both orientations. -/
@[expose] public section

namespace Sarkozy.Target.MovingTrace
open Finset Sarkozy.Labellings Sarkozy.SecondOrder

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p

private noncomputable def innerSum (S : Finset K) (x : K) : ℝ :=
  ((∑ y, quadraticChar K ((∏ a ∈ S, (y-a)) * (y-x)) : ℤ) : ℝ)

private theorem at_root (w : Weil) (hp : p ≠ 2) {S : Finset K} (hs : 2 ≤ S.card)
    {x : K} (hx : x ∈ S) : |innerSum S x| ≤ ((S.card : ℝ)-2)*Real.sqrt p + 1 := by
  have hc := card_erase_of_mem hx
  have h := w p hp (S.erase x) (card_pos.mp (by omega))
  change |((rootSum (S.erase x) : ℤ) : ℝ)| ≤ _ at h
  rw [hc,Nat.cast_sub (by omega : 1 ≤ S.card),Nat.cast_one] at h
  unfold innerSum
  rw [kernelSum_eq_of_mem S hx,Int.cast_sub]
  apply (abs_sub _ _).trans
  have hχ := abs_chiA_le_one (S.erase x) x
  unfold chiA at hχ
  linarith only [h,hχ]

private theorem inner_sum_eq (S A : Finset K) : (sigmaRA p S A : ℝ) = ∑ x, chiA p A x * innerSum S x := by
  unfold sigmaRA innerSum chiA
  push_cast
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  rw [← Int.cast_mul,← map_mul]
  congr 2
  ring

private theorem twist_complement (w : Weil) (hp : p ≠ 2) (S A : Finset K) (ha : A.Nonempty) :
    |∑ x ∈ Sᶜ, chiA p A x| ≤ ((A.card : ℝ)-1)*Real.sqrt p + S.card := by
  have h := w p hp A ha
  have total : (∑ x, chiA p A x) = (rootSum A : ℝ) := by simp [chiA,rootSum]
  have hsum := sum_add_sum_compl S (chiA p A)
  rw [total] at hsum
  have hsmall : |∑ x ∈ S, chiA p A x| ≤ (S.card : ℝ) := by
    apply (abs_sum_le_sum_abs ..).trans
    simpa using sum_le_sum (fun x (_ : x ∈ S) => abs_chiA_le_one A x)
  rw [show (∑ x ∈ Sᶜ, chiA p A x) = (rootSum A : ℝ) - ∑ x ∈ S, chiA p A x by linarith only [hsum]]
  exact (abs_sub _ _).trans (add_le_add h hsmall)

private theorem oriented (D : TameTheory p) (w : Weil) (hp : p ≠ 2) {S A : Finset K}
    (hs : 2 ≤ S.card) (ha : A.Nonempty) :
    |(sigmaRA p S A : ℝ)| ≤ p * twoVarBound p S.card A.card (S ∩ A).card := by
  let r := Real.sqrt (p : ℝ)
  let e : ℝ := if Odd S.card then 1 else 0
  let f := fun x => chiA p A x * innerSum S x
  let g := fun x => chiA p A x * tau p S x
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ‹Fact p.Prime›.out.ne_zero
  have hr : 0 < r := Real.sqrt_pos.mpr (Nat.cast_pos.mpr ‹Fact p.Prime›.out.pos)
  have hrp : (p : ℝ) = r^2 := (Real.sq_sqrt (Nat.cast_nonneg p)).symm
  have raw (x : K) : f x = (p:ℝ)*g x - e * chiA p A x := by
    unfold f g e innerSum tau
    field_simp
    ring
  have split : (sigmaRA p S A : ℝ) =
      (∑ x ∈ S, f x) + ((p : ℝ) * ∑ x ∈ Sᶜ, g x - e * ∑ x ∈ Sᶜ, chiA p A x) := by
    rw [inner_sum_eq, ← sum_add_sum_compl S f]
    congr 1
    simp only [mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun x _ => raw x
  have singular : |∑ x ∈ S, f x| ≤ S.card * (((S.card : ℝ)-2)*r+1) := by
    apply (abs_sum_le_sum_abs ..).trans
    have H := sum_le_sum fun x (hx : x ∈ S) =>
      mul_le_mul (abs_chiA_le_one A x) (at_root w hp hs hx) (abs_nonneg _) zero_le_one
    simpa [f,abs_mul,r,mul_add] using H
  have extSum : ∑ x ∈ (S ∪ A)ᶜ, g x = ∑ x ∈ Sᶜ, g x := by
    apply sum_subset (compl_subset_compl.mpr subset_union_left)
    intro x hx hn
    have hxA := (mem_union.mp (notMem_compl.mp hn)).resolve_left (mem_compl.mp hx)
    have hz : (∏ a ∈ A, (x - a)) = 0 := prod_eq_zero hxA (sub_self x)
    simp only [g,chiA,hz,quadraticChar_zero,Int.cast_zero,zero_mul]
  have smooth := D.first hp hs ha
  change |∑ x ∈ (S ∪ A)ᶜ, g x| ≤ _ at smooth
  rw [extSum] at smooth
  have parity := twist_complement w hp S A ha
  have he : 0 ≤ e := by unfold e; split <;> norm_num
  rw [split]
  have h₁ := mul_le_mul_of_nonneg_left smooth (Nat.cast_nonneg (α := ℝ) p)
  have h₂ := mul_le_mul_of_nonneg_left parity he
  have hsmooth : |(p:ℝ) * ∑ x ∈ Sᶜ, g x| ≤ (p:ℝ) * ((((S ∪ A).card:ℝ)-1) * gam S.card) := by
    simpa only [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) p)] using h₁
  have hparity : |e * ∑ x ∈ Sᶜ, chiA p A x| ≤ e * (((A.card:ℝ)-1)*r+S.card) := by
    simpa only [abs_mul, abs_of_nonneg he] using h₂
  have H := (abs_add_le ..).trans (add_le_add singular ((abs_sub _ _).trans (add_le_add hsmooth hparity)))
  apply H.trans_eq
  have hc : ((S ∪ A).card : ℝ) + (S ∩ A).card = S.card + A.card := by
    exact_mod_cast card_union_add_card_inter S A
  have hu : ((S ∪ A).card : ℝ) = S.card + A.card - (S ∩ A).card := by linarith
  rw [hu]
  unfold twoVarBound
  change _ = (p:ℝ)*(_ + (if Odd S.card then _ else 0) + _)
  change _ = (p : ℝ) * ((gam S.card : ℝ) * ((S.card : ℝ) + A.card - (S ∩ A).card - 1) + (if Odd S.card then ((A.card : ℝ)-1) * (1/r) + S.card * (1/r)^2 else 0) + S.card * (((S.card : ℝ)-2)*(1/r) + (1/r)^2))
  change _ + (_ + e * (((A.card : ℝ)-1)*r + S.card)) = _
  rw [hrp]
  unfold e
  split_ifs <;> field_simp [ne_of_gt hr] <;> ring

private theorem exchange (S A : Finset K) : |(sigmaRA p S A : ℝ)| = |(sigmaRA p A S : ℝ)| := by
  have eq : sigmaRA p S A = quadraticChar K (-1) * sigmaRA p A S := by
    unfold sigmaRA
    rw [sum_comm,mul_sum]
    apply sum_congr rfl
    intro x _
    rw [mul_sum]
    apply sum_congr rfl
    intro y _
    rw [← map_mul]
    congr 1
    ring
  have one : |(quadraticChar K (-1) : ℝ)| = 1 := by
    exact_mod_cast quadraticChar_abs_eq_one (neg_ne_zero.mpr (one_ne_zero : (1:K) ≠ 0))
  rw [eq,Int.cast_mul,abs_mul,one,one_mul]

/-- The paper's H4 with the intersection correction, arbitrary nonzero
leading coefficients and the interchanged estimate when both sets have
at least two elements. -/
theorem LiteratureCurves.toTwoVariable (L : LiteratureCurves) : TwoVariable := by
  intro p hprime hp S A c d hc hd hs ha
  obtain ⟨D⟩ := L p hp
  let w := L.toNormalizedWeil.toOddDegreeWeil.toWeil
  have h := oriented D w hp hs (card_pos.mp ha)
  have eq : (∑ y, ∑ z, quadraticChar (ZMod p)
      ((c * ∏ a ∈ S, (y-a)) * (d * ∏ b ∈ A, (z-b)) * (y-z))) =
      quadraticChar (ZMod p) (c*d) * sigmaRA p S A := by
    unfold sigmaRA
    rw [mul_sum]
    apply sum_congr rfl
    intro y _
    rw [mul_sum]
    apply sum_congr rfl
    intro z _
    rw [← map_mul]
    congr 1
    ring
  have one : |(quadraticChar (ZMod p) (c*d) : ℝ)| = 1 := by
    exact_mod_cast quadraticChar_abs_eq_one (mul_ne_zero hc hd)
  dsimp only
  rw [eq,Int.cast_mul,abs_mul,one,one_mul]
  refine ⟨h,fun hA => ?_⟩
  rw [exchange S A,inter_comm S A]
  exact oriented D w hp hA (card_pos.mp (by omega))

end Sarkozy.Target.MovingTrace
