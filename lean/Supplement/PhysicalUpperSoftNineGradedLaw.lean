module

public import Supplement.PhysicalUpperSoftNineOrders

/-! Pinned and unpinned density bounds on the physical signed nine-label
graphs, with their verified insertion orders. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Insertion
open Finset Sarkozy.Labellings Sarkozy.UpperComparison Sarkozy.FiveType.Blocks
variable {p : ℕ} [Fact p.Prime]

noncomputable def budget (p : ℕ) (c : ℕ × ℕ) : ℝ := ((c.1:ℝ)*Real.sqrt p+c.2)/p

theorem valid_price {V : Type*} [Fintype V] [LinearOrder V] (w : WeilBound (ZMod p)) (h3 : p%4=3)
    (D : V → V → ℚ) (h : ∀ i j,|D i j|≤1) (skew : ∀ i j,D j i= -D i j)
    (ν : V → FiniteLaw (ZMod p)) (A : Finset V) (l : List V) (c : ℕ × ℕ) (valid : ValidOrder D A l c)
    (uniform : ∀ i ∉ A,ν i=FiniteLaw.uniform (ZMod p)) :
    let μ := blockLaw ν
    μ.expect (graphPrefix D h A).value*(1-budget p c)≤μ.expect (graphPrefix D h univ).value ∧
    μ.expect (graphPrefix D h univ).value≤μ.expect (graphPrefix D h A).value*Real.exp (budget p c) := by
  have fresh (i : V) (hi : i∈l) : i∉A := by
    have hm := List.mem_toFinset.mpr hi
    rw [valid.2.1] at hm
    exact mem_compl.mp hm
  have one := graded_expect w h3 D h skew ν A l valid.1 fresh (fun i hi => uniform i (fresh i hi))
  dsimp only at one ⊢
  rw [valid.2.1,show A∪Aᶜ=univ by ext; simp] at one
  have hcharge : errorSum p (steps D A l)≤budget p c := by
    rw [errorSum_eq]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast valid.2.2.1) (Real.sqrt_nonneg _))
      (by exact_mod_cast valid.2.2.2)
  have pos := (blockLaw ν).expect_nonneg (graphPrefix D h A).nonneg
  exact ⟨(mul_le_mul_of_nonneg_left (sub_le_sub_left hcharge 1) pos).trans one.1,
    one.2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hcharge) pos)⟩

theorem old_edges (k : Fin 3) : (∀ i j,|old k i j|≤1) ∧ (∀ i j,old k j i= -old k i j) ∧
    (∀ i j,(i,j)∈(halfGraph k).E ↔ old k i j=1) := by fin_cases k <;> decide +kernel

theorem new_edges (k : Fin 3) (φ : Pat (st k)) : ∀ i j,|new φ i j|≤1 := by
  fin_cases k <;> revert φ <;> decide +kernel

theorem joint_skew (k : Fin 3) (D : Coeff) (v u : Whole) : joint k D u v = -joint k D v u := by
  unfold joint
  cases (finSumFinEquiv.symm u : I ⊕ I) with
  | inl i => cases (finSumFinEquiv.symm v : I ⊕ I) with
             | inl j => exact (old_edges k).2.1 j i
             | inr j => simp
  | inr i => cases (finSumFinEquiv.symm v : I ⊕ I) with
             | inl j => rfl
             | inr j => exact (old_edges k).2.1 j i

theorem joint_unit (k : Fin 3) (D : Coeff) (h : ∀ i j,|D i j|≤1) (flip : Bool) (v u : Whole) :
    |joint k (oriented flip D) v u|≤1 := by
  have orient (i j : I) : |oriented flip D i j|≤1 := by
    cases flip
    · exact h i j
    · simpa only [oriented,ite_true,abs_neg] using h j i
  unfold joint
  cases (finSumFinEquiv.symm v : I ⊕ I) with
  | inl i => cases (finSumFinEquiv.symm u : I ⊕ I) with
             | inl j => exact (old_edges k).1 i j
             | inr j => exact orient i j
  | inr i => cases (finSumFinEquiv.symm u : I ⊕ I) with
             | inl j => simpa only [abs_neg] using orient j i
             | inr j => exact (old_edges k).1 i j

theorem physical_half_price (w : WeilBound (ZMod p)) (h3 : p%4=3) (k : Fin 3) :
    let ν := fun _ : I => FiniteLaw.uniform (ZMod p)
    let μ := blockLaw ν
    let H := graphPrefix (old k) (old_edges k).1 (univ : Finset I)
    1-budget p (halfCap k)≤μ.expect H.value ∧ μ.expect H.value≤Real.exp (budget p (halfCap k)) := by
  let ν := fun _ : I => FiniteLaw.uniform (ZMod p)
  have h := valid_price w h3 (old k) (old_edges k).1 (old_edges k).2.1 ν ∅ (halfOrder k) (halfCap k)
    (half_orders k) (fun _ _ => rfl)
  have eq : (graphPrefix (p:=p) (old k) (old_edges k).1 ∅).value=fun _ => 1 := by
    funext x
    simp [graphPrefix,rectangle]
  simpa only [eq,FiniteLaw.expect_const,one_mul] using h

set_option maxHeartbeats 1500000 in
theorem physical_pinned_price (w : WeilBound (ZMod p)) (h3 : p%4=3) (k : Fin 3) (φ : Pat (st k))
    (hc : upperFate (ordinary (st k) φ)=.changed) (flip soft : Bool) (ν : Whole → FiniteLaw (ZMod p))
    (uniform : ∀ i ∉ pinned,ν i=FiniteLaw.uniform (ZMod p)) :
    let D := if soft then new φ else old k
    let u : ∀ i j,|D i j|≤1 := by cases soft; exact (old_edges k).1; exact new_edges k φ
    let J := joint k (oriented flip D)
    let c := if soft then newCap k else oldCap k
    let h := joint_unit k D u flip
    let μ := blockLaw ν
    μ.expect (graphPrefix J h pinned).value*(1-budget p c)≤μ.expect (graphPrefix J h univ).value ∧
      μ.expect (graphPrefix J h univ).value≤μ.expect (graphPrefix J h pinned).value*Real.exp (budget p c) := by
  cases soft
  · exact valid_price w h3 (joint k (oriented flip (old k))) (joint_unit k (old k) (old_edges k).1 flip)
      (joint_skew k (oriented flip (old k))) ν pinned (oldOrder k) _ (old_orders k flip) uniform
  · exact valid_price w h3 (joint k (oriented flip (new φ))) (joint_unit k (new φ) (new_edges k φ) flip)
      (joint_skew k (oriented flip (new φ))) ν pinned (newOrder k φ flip) _ (new_orders k φ hc flip) uniform

end Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Insertion
