module

public import Supplement.FourCycleIncidenceGram

/-! The mean-zero energy estimate for the projective incidence Gram. -/
@[expose] public section

namespace Sarkozy.DLK.Incidence

open Finset Sarkozy.Target

private def delta {A : Type*} [DecidableEq A] (x y : A) : ℝ := if x=y then 1 else 0

private def energy {X : Type*} [Fintype X] (v : X → ℝ) (K : X → X → ℝ) :=
  ∑ x, ∑ y, v x * v y * K x y

section Finite
variable {X Q : Type*} [Fintype X] [Fintype Q] (v : X → ℝ)

private theorem energy_gram (k : X → Q → ℝ) :
    energy v (fun x y => ∑ q, k x q*k y q) = ∑ q, (∑ x, v x*k x q)^2 := by
  unfold energy
  simp only [sq,sum_mul,mul_sum]
  rw [sum_comm (f:=fun x y => ∑ q, _)]
  calc
    _ = ∑ y, ∑ q, ∑ x, v x * v y * (k x q * k y q) := by
      apply sum_congr rfl; intro y _; rw [sum_comm]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl; intro q _
      rw [sum_comm]
      apply sum_congr rfl; intro x _
      apply sum_congr rfl; intro y _; ring

private theorem energy_add (K L : X → X → ℝ) :
    energy v (fun x y => K x y + L x y) = energy v K + energy v L := by
  simp only [energy,mul_add,sum_add_distrib]

private theorem energy_sub (K L : X → X → ℝ) :
    energy v (fun x y => K x y - L x y) = energy v K - energy v L := by
  simp only [energy,mul_sub,sum_sub_distrib]

private theorem energy_scale (c : ℝ) (K : X → X → ℝ) :
    energy v (fun x y => c*K x y) = c*energy v K := by
  simp only [energy,mul_sum]
  apply sum_congr rfl; intro x _
  apply sum_congr rfl; intro y _; ring

private theorem energy_one : energy v (fun _ _ => 1) = (∑ x, v x)^2 := by
  simp only [energy,mul_one,sq,sum_mul,mul_sum]
  rw [sum_comm]

private theorem energy_delta [DecidableEq X] (f : X → X) :
    energy v (fun x y => delta (f x) y) = ∑ x, v x*v (f x) := by
  simp [energy,delta,mul_ite]

end Finite

variable {p : ℕ} [Fact p.Prime]

abbrev Index (p : ℕ) [Fact p.Prime] := ↥(distinctPairs p)

private theorem idx_ne (x : Index p) : x.val.1 ≠ x.val.2 :=
  (mem_filter.mp x.property).2

private def flip (x : Index p) : Index p :=
  ⟨x.val.swap,mem_filter.mpr ⟨mem_univ _,(idx_ne x).symm⟩⟩

private def reversePair : Index p ≃ Index p where
  toFun := flip
  invFun := flip
  left_inv _ := rfl
  right_inv _ := rfl

private def hits (x : Index p) (a : Point p) := delta x.val.1 a + delta x.val.2 a

private theorem same_point (a b : Point p) :
    (∑ i, delta a i*delta b i) = delta a b := by
  classical
  simp [delta]

private theorem overlap (x y : Index p) :
    (∑ i, hits x i*hits y i) =
      delta x.val.1 y.val.1 + delta x.val.1 y.val.2 + delta x.val.2 y.val.1 + delta x.val.2 y.val.2 := by
  simp only [hits,add_mul,mul_add,sum_add_distrib,same_point]; ring

private def entry (x : Index p) (q : Quad p) : ℝ := (row x.val.1 x.val.2 q : ℝ)

private theorem scaled_gram (h2 : p ≠ 2) (x y : Index p) :
    (∑ q, entry x q * entry y q) = (p:ℝ)*(p-1) * ((p:ℝ)*(delta x y + delta (flip x) y) -
      (∑ i, hits x i * hits y i) + 1) := by
  rw [overlap]
  have h := congrArg (Int.cast (R:=ℝ)) (gram_formula h2 (idx_ne x) (idx_ne y))
  have same : ((x.val.1,x.val.2)=(y.val.1,y.val.2)) ↔ x=y := Subtype.ext_iff.symm
  have rev : ((x.val.1,x.val.2)=(y.val.2,y.val.1)) ↔ flip x=y := by
    constructor
    · intro eq; apply Subtype.ext; exact congrArg Prod.swap eq
    · intro eq; exact congrArg (fun z : Index p => z.val.swap) eq
  simpa only [gram,entry,eqWeight,delta,Int.cast_sum,Int.cast_mul,Int.cast_add,Int.cast_sub,
    Int.cast_natCast,Int.cast_one,Int.cast_zero,apply_ite, same, rev] using h

/-- The larger matrix, with all coefficient triples as columns, controls
the mean-zero space without estimating a single character-table entry. -/
theorem centered_gram (h2 : p ≠ 2) (v : Index p → ℝ) (hz : ∑ x, v x = 0) :
    (∑ q : Quad p, (∑ x : Index p, v x * ((quadraticChar (ZMod p)
      (value q x.val.1 * value q x.val.2) : ℤ) : ℝ))^2) ≤
      2*(p:ℝ)^2*(p-1)*∑ x, (v x)^2 := by
  have toEntry (x : Index p) (q : Quad p) : ((quadraticChar (ZMod p)
      (value q x.val.1 * value q x.val.2) : ℤ) : ℝ) = entry x q := by rw [map_mul]; rfl
  simp_rw [toEntry]
  rw [←energy_gram]
  simp_rw [scaled_gram h2]
  rw [energy_scale,energy_add,energy_one,hz,zero_pow (by decide),add_zero,energy_sub,energy_scale,
    energy_add,energy_gram]
  have selfTerm : energy v (fun x y => delta x y) = ∑ x, (v x)^2 := by
    simpa only [sq,id_eq] using energy_delta v id
  rw [selfTerm,energy_delta]
  have a : (∑ x, v x*v (flip x)) ≤ ∑ x, (v x)^2 := by
    have h := sum_le_sum (s:=univ) (fun x _ => show 2*(v x*v (flip x)) ≤ (v x)^2+(v (flip x))^2 by
      nlinarith only [sq_nonneg (v x-v (flip x))])
    rw [←mul_sum,sum_add_distrib,show (∑ x, (v (flip x))^2) = ∑ x,(v x)^2 from reversePair.sum_comp (fun x => (v x)^2)] at h
    linarith
  have b : 0 ≤ ∑ i, (∑ x, v x * hits x i)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have pp : 0 ≤ (p:ℝ)*(p-1) := by
    have hp : (2:ℝ) ≤ p := by exact_mod_cast (Fact.out : Nat.Prime p).two_le
    exact mul_nonneg (by linarith) (by linarith)
  have t : (p:ℝ)*((∑ x, (v x)^2)+∑ x,v x*v (flip x)) - ∑ i, (∑ x,v x*hits x i)^2 ≤
      (p:ℝ)*(2*∑ x,(v x)^2) := by
    nlinarith only [mul_nonneg (Nat.cast_nonneg p (α:=ℝ)) (sub_nonneg.mpr a),b]
  exact (mul_le_mul_of_nonneg_left t pp).trans_eq (by ring)

end Sarkozy.DLK.Incidence
