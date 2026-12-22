module

public import Sarkozy.Labellings.ConditionalCharacter

/-! Two fresh roots in a prescribed quadratic cell. Appending the first
root gives a difference of two one-character soft counts. -/

@[expose] public section

open scoped BigOperators

namespace Sarkozy.Labellings

open Finset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem soft_pair_sum_bound (hW : WeilBound F) (β : I → F)
    (hβ : Function.Injective β) (s : I → ℤ) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (t v : F) (ne : v≠t) (hv : ∀i,v≠β i) (ht : ∀ i, t ≠ β i) :
    |((∑ x, quadraticChar F (x-v)*quadraticChar F (x - t) *
      ∏ i, (1 + s i * quadraticChar F (x - β i)) : ℤ) : ℝ)| ≤
      softCountError F (Fintype.card I + 2) + 2*softCountError F (Fintype.card I+1)+softCountError F (Fintype.card I) := by
  let β' : Option I → F := fun o => match o with
    | none => t
    | some i => β i
  let s' : Option I → ℤ := fun o => match o with
    | none => 1
    | some i => s i
  have hinj : Function.Injective β' := by
    intro a b hab
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some j => exact False.elim (ht j hab)
    | some i =>
      cases b with
      | none => exact False.elim (ht i hab.symm)
      | some j => exact congrArg some (hβ hab)
  have hs' : ∀ o, s' o = 1 ∨ s' o = -1 := by
    intro o
    cases o with
    | none => exact Or.inl rfl
    | some i => exact hs i
  have h0 := soft_character_sum_bound hW β hβ s hs v hv
  have h1 := soft_character_sum_bound hW β' hinj s' hs' v (fun o=>by cases o with
    | none => exact ne
    | some j => exact hv j)
  simp only [Fintype.card_option] at h1
  have eq : (∑x,quadraticChar F (x-v)*quadraticChar F (x-t)*∏i,(1+s i*quadraticChar F (x-β i)):ℤ)=
      (∑x,quadraticChar F (x-v)*∏o,(1+s' o*quadraticChar F (x-β' o)))-
      ∑x,quadraticChar F (x-v)*∏i,(1+s i*quadraticChar F (x-β i)) := by
    rw [←sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    rw [Fintype.prod_option]
    dsimp only [β',s'];ring
  rw [eq,Int.cast_sub]
  exact ((abs_sub ..).trans (add_le_add h1 h0)).trans_eq (by ring)
theorem weighted_admissible_split (β : I → F) (s : I → ℤ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (M : Finset F) (hM : ∀ i, β i ∈ M) (f : F→ℤ) :
    (2 ^ Fintype.card I * ∑ x ∈ admissible β s M, f x : ℤ) =
      (∑ x, f x *
        ∏ i, (1 + s i * quadraticChar F (x - β i))) -
      ∑ x ∈ M, f x *
        ∏ i, (1 + s i * quadraticChar F (x - β i)) := by
  rw [← sum_compl_add_sum M, add_sub_cancel_right]
  have hpoint (x : F) (hx : x ∈ Mᶜ) :
      f x * (∏ i, (1 + s i * quadraticChar F (x - β i))) =
        if ∀ i, quadraticChar F (x - β i) = s i then
          2 ^ Fintype.card I * f x else 0 := by
    rw [prod_soft_eq β s hs (x := x) (fun i h => (mem_compl.mp hx) (h.symm ▸ hM i))]
    split_ifs <;> ring
  rw [sum_congr rfl hpoint, ← sum_filter, ← mul_sum]
  congr 2
  ext x
  simp only [admissible, mem_filter, mem_univ, mem_compl, true_and]

theorem pair_admissible_bound (hW : WeilBound F) (β : I → F)
    (hβ : Function.Injective β) (s : I → ℤ) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (M : Finset F) (hM : ∀ i, β i ∈ M) (t v : F) (ne : v≠t) (hv : ∀i,v≠β i) (ht : ∀ i, t ≠ β i) :
    (2 : ℝ) ^ Fintype.card I *
      |((∑ x ∈ admissible β s M, (quadraticChar F (x-v)*quadraticChar F (x-t)) : ℤ) : ℝ)| ≤
      softCountError F (Fintype.card I + 2) + 2*softCountError F (Fintype.card I + 1) + softCountError F (Fintype.card I) +
        2 ^ Fintype.card I * M.card := by
  have hsplit := weighted_admissible_split β s hs M hM (fun x=>quadraticChar F (x-v)*quadraticChar F (x-t))
  have hsoft := soft_pair_sum_bound hW β hβ s hs t v ne hv ht
  have hMsum : |(∑ x ∈ M, (quadraticChar F (x-v)*quadraticChar F (x-t)) *
      ∏ i, (1 + s i * quadraticChar F (x - β i)) : ℤ)| ≤
        2 ^ Fintype.card I * M.card := by
    calc
      _ ≤ ∑ _x ∈ M, (2 : ℤ) ^ Fintype.card I :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => by
          rw [mul_assoc,abs_mul]
          have one : |quadraticChar F (x-v)|≤1 := by
            rcases quadraticChar_isQuadratic F (x-v) with h|h|h <;> simp [h]
          exact (mul_le_mul one (abs_character_soft_le β s hs t x) (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
      _ = _ := by simp [mul_comm]
  have hsplitR : (2 : ℝ) ^ Fintype.card I *
      ((∑ x ∈ admissible β s M, (quadraticChar F (x-v)*quadraticChar F (x-t)) : ℤ) : ℝ) =
      ((∑ x, (quadraticChar F (x-v)*quadraticChar F (x-t)) *
        ∏ i, (1 + s i * quadraticChar F (x - β i)) : ℤ) : ℝ) -
      ((∑ x ∈ M, (quadraticChar F (x-v)*quadraticChar F (x-t)) *
        ∏ i, (1 + s i * quadraticChar F (x - β i)) : ℤ) : ℝ) := by
    exact_mod_cast hsplit
  have hMR : |((∑ x ∈ M, (quadraticChar F (x-v)*quadraticChar F (x-t)) *
      ∏ i, (1 + s i * quadraticChar F (x - β i)) : ℤ) : ℝ)| ≤
        (2 : ℝ) ^ Fintype.card I * M.card := by exact_mod_cast hMsum
  calc
    _ = |(2 : ℝ) ^ Fintype.card I *
        ((∑ x ∈ admissible β s M, (quadraticChar F (x-v)*quadraticChar F (x-t)) : ℤ) : ℝ)| := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ Fintype.card I)]
    _ ≤ _ := by rw [hsplitR]; exact (abs_sub _ _).trans (add_le_add hsoft hMR)

end Sarkozy.Labellings
