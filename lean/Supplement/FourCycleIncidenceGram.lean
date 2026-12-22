module

public import Supplement.FourCycleIncidenceMoments

/-! The full coefficient-triple Gram of ordered projective pairs. On mean-zero
tests the incidence term is a negative sum of squares. -/
@[expose] public section

namespace Sarkozy.DLK.Incidence

open Finset Sarkozy.Target

variable {p : ℕ} [Fact p.Prime]

local notation "χ" => quadraticChar (ZMod p)

def row (a b : Point p) (q : Quad p) : ℤ := χ (value q a) * χ (value q b)

theorem row_swap (a b : Point p) (q : Quad p) : row b a q = row a b q := mul_comm _ _

theorem point_outside (a b : Point p) : ∃ c : Point p, a ≠ c ∧ b ≠ c := by
  have h : ({a,b} : Finset (Point p)).card < (univ : Finset (Point p)).card := by
    apply lt_of_le_of_lt card_le_two
    have hp := (Fact.out : Nat.Prime p).two_le
    simp only [card_univ,Point,Fintype.card_option,ZMod.card]
    omega
  obtain ⟨c,hc⟩ := sdiff_nonempty_of_card_lt_card h
  have n := (mem_sdiff.mp hc).2
  exact ⟨c,fun e => n (by simp [e]),fun e => n (by simp [e])⟩

theorem diagonal_moment (hp : p ≠ 2) {a b : Point p} (ab : a ≠ b) :
    (∑ q : Quad p, row a b q * row a b q) = (p:ℤ)*(p-1)^2 := by
  obtain ⟨c,ac,bc⟩ := point_outside a b
  let F (v : Quad p) := (χ v.1)^2 * (χ v.2.1)^2
  calc
    _ = ∑ q, F (evalEquiv ab ac bc q) := by
      apply sum_congr rfl; intro q _
      change (χ (value q a)*χ (value q b)) * _ = (χ (value q a))^2 * (χ (value q b))^2
      unfold row; ring
    _ = ∑ v, F v := (evalEquiv ab ac bc).sum_comp _
    _ = _ := by
      simp only [F,Fintype.sum_prod_type, sum_const,card_univ,ZMod.card,nsmul_eq_mul]
      have inner (x : ZMod p) : (∑ y : ZMod p, (p:ℤ)*((χ x)^2*(χ y)^2)) = ((p:ℤ)*(p-1))*(χ x)^2 := by
        simp_rw [←mul_assoc]
        rw [←mul_sum,chi_squared_sum hp]
        ring
      simp_rw [inner]
      rw [←mul_sum,chi_squared_sum hp]
      ring

theorem shared_moment (hp : p ≠ 2) {a b c : Point p} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    (∑ q : Quad p, row a b q * row a c q) = 0 := by
  let F (v : Quad p) := ((χ v.1)^2 * χ v.2.1) * χ v.2.2
  calc
    _ = ∑ q, F (evalEquiv ab ac bc q) := by
      apply sum_congr rfl; intro q _
      change (χ (value q a)*χ (value q b)) * _ = _ * χ (value q c)
      dsimp [row,F,evalEquiv,evaluate]; ring
    _ = ∑ v, F v := (evalEquiv ab ac bc).sum_comp _
    _ = _ := by simp only [F,Fintype.sum_prod_type,←mul_sum,chi_sum hp,mul_zero,sum_const_zero]

def gram (a b c d : Point p) := ∑ q : Quad p, row a b q * row c d q

theorem gram_swap_left (a b c d : Point p) : gram b a c d = gram a b c d := by
  unfold gram
  simp only [row_swap a b]

theorem gram_swap_right (a b c d : Point p) : gram a b d c = gram a b c d := by
  unfold gram
  simp only [row_swap c d]

def eqWeight {α : Type*} [DecidableEq α] (a b : α) : ℤ := if a=b then 1 else 0

/-- Projective scaling is still present, giving a factor of p−1 in this Gram. -/
theorem gram_formula (hp : p ≠ 2) {a b c d : Point p} (ab : a ≠ b) (cd : c ≠ d) :
    gram a b c d = (p:ℤ)*(p-1) *
      ((p:ℤ)*(eqWeight (a,b) (c,d)+eqWeight (a,b) (d,c)) -
        (eqWeight a c+eqWeight a d+eqWeight b c+eqWeight b d)+1) := by
  rcases eq_or_ne a c with rfl | ac
  · rcases eq_or_ne b d with rfl | bd
    · rw [gram,diagonal_moment hp ab]
      simp [eqWeight,ab,ab.symm]; ring
    · rw [gram,shared_moment hp ab cd bd]
      simp [eqWeight,ab.symm,cd,bd]
  · rcases eq_or_ne a d with rfl | ad
    · rw [gram_swap_right a b a c]
      rcases eq_or_ne b c with rfl | bc
      · rw [gram,diagonal_moment hp ab]
        simp [eqWeight,ab,ab.symm]; ring
      · rw [gram,shared_moment hp ab ac bc]
        simp [eqWeight,ab.symm,ac,bc]
    · rcases eq_or_ne b c with rfl | bc
      · rw [gram_swap_left b a b d,gram,shared_moment hp ab.symm cd ad]
        simp [eqWeight,ab,ad,cd]
      · rcases eq_or_ne b d with rfl | bd
        · rw [gram_swap_left b a c b,gram_swap_right b a b c,gram,shared_moment hp ab.symm cd.symm ac]
          simp [eqWeight,ab,ac,bc]
        · have h := disjoint_moment hp ab ac bc ad bd cd
          have e : gram a b c d = (p:ℤ)*(p-1) := by simpa only [gram,row,mul_assoc] using h
          rw [e]
          simp [eqWeight,ac,ad,bc,bd]

end Sarkozy.DLK.Incidence
