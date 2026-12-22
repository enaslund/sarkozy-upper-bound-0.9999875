module

public import Supplement.PhysicalUpperSoftNinePrefixDensity

/-! Accumulated graded insertion prices for an arbitrary pinned prefix
and an explicit order of the remaining uniformly distributed labels. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Insertion
open Finset Sarkozy.Labellings Sarkozy.FiveType.Blocks
variable {p : ℕ} [Fact p.Prime] {V : Type*} [Fintype V] [LinearOrder V]

def steps (D : V → V → ℚ) (A : Finset V) : List V → List (ℕ × ℕ)
  | [] => []
  | v::rs => ((neighbors D A v).card,A.card)::steps D (insert v A) rs

noncomputable def errorSum (p : ℕ) (L : List (ℕ × ℕ)) : ℝ :=
  (L.map (fun t => (softError p t.1+(2:ℝ)^t.1*t.2)/p)).sum

omit [Fact p.Prime] in
private theorem error_nonneg (L : List (ℕ × ℕ)) : 0≤errorSum p L := by
  induction L with
  | nil => simp [errorSum]
  | cons t L ih =>
    change 0≤(softError p t.1+(2:ℝ)^t.1*t.2)/p+errorSum p L
    exact add_nonneg (div_nonneg (add_nonneg (softError_nonneg ..) (by positivity)) (Nat.cast_nonneg _)) ih

theorem graded_expect (w : WeilBound (ZMod p)) (h3 : p%4=3) (D : V → V → ℚ) (h : ∀ i j,|D i j|≤1)
    (skew : ∀ i j,D j i= -D i j) (ν : V → FiniteLaw (ZMod p)) (A : Finset V) (order : List V)
    (nodup : order.Nodup) (freshness : ∀ i ∈ order,i∉A) (uniform : ∀ i ∈ order,ν i=FiniteLaw.uniform (ZMod p)) :
    let μ := blockLaw ν
    let budget := errorSum p (steps D A order)
    let prev := μ.expect (graphPrefix D h A).value
    let last := μ.expect (graphPrefix D h (A ∪ order.toFinset)).value
    prev*(1-budget)≤last ∧ last≤prev*Real.exp budget := by
  let μ := blockLaw ν
  let mass := fun A : Finset V => μ.expect (graphPrefix D h A).value
  have nn (B : Finset V) : 0≤ mass B := μ.expect_nonneg (graphPrefix D h B).nonneg
  change mass A*(1-errorSum p (steps D A order))≤ mass (A ∪ order.toFinset) ∧
    mass (A ∪ order.toFinset)≤ mass A*Real.exp (errorSum p (steps D A order))
  induction order generalizing A with
  | nil => simp [steps,errorSum]
  | cons v rs ih =>
    obtain ⟨hv,hn⟩ := List.nodup_cons.mp nodup
    have nova := freshness v (List.mem_cons_self ..)
    have tail := ih (insert v A) hn (fun i hi => by
        rw [mem_insert,not_or]
        exact ⟨fun he => hv (he ▸ hi),freshness i (List.mem_cons_of_mem _ hi)⟩)
      (fun i hi => uniform i (List.mem_cons_of_mem _ hi))
    have one := extend_price w ν (graphPrefix D h A) D h v nova (uniform v (List.mem_cons_self ..))
    have eq : ((graphPrefix (p:=p) D h A).extend D h v nova).value=(graphPrefix D h (insert v A)).value :=
      funext (graphPrefix_extend h3 D h skew A v nova)
    dsimp only at one
    rw [eq] at one
    let t := (neighbors D A v).card
    let e := (softError p t+(2:ℝ)^t*A.card)/p
    let b := errorSum p (steps D (insert v A) rs)
    have add : errorSum p (steps D A (v::rs))=e+b := rfl
    have he : 0≤e := div_nonneg (add_nonneg (softError_nonneg ..) (by positivity)) (Nat.cast_nonneg _)
    have hb : 0≤b := error_nonneg _
    have unions : A ∪ (v::rs).toFinset=insert v A ∪ rs.toFinset := by ext; simp
    rw [add,unions]
    have lower : mass A*(1-e)≤ mass (insert v A) :=
      (mul_le_mul_of_nonneg_left (le_max_right 0 _) (nn A)).trans one.1
    have upper : mass (insert v A)≤ mass A*(1+e) := by
      apply one.2.trans (mul_le_mul_of_nonneg_left ?_ (nn A))
      unfold upperRate
      exact add_le_add_right (div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (Nat.cast_nonneg _)) _
    constructor
    · by_cases b1 : b≤1
      · apply le_trans _ ((mul_le_mul_of_nonneg_right lower (sub_nonneg.mpr b1)).trans tail.1)
        apply mul_le_mul_of_nonneg_left _ (nn A) |>.trans_eq (mul_assoc ..).symm
        nlinarith only [mul_nonneg he hb]
      · apply (mul_nonpos_of_nonneg_of_nonpos (nn A) (by linarith)).trans (nn _)
    · apply tail.2.trans
      rw [Real.exp_add,←mul_assoc]
      exact mul_le_mul_of_nonneg_right (upper.trans (mul_le_mul_of_nonneg_left
        (by simpa only [add_comm e] using Real.add_one_le_exp e) (nn A))) (Real.exp_pos _).le

end Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Insertion
