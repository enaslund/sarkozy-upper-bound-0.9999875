module

public import Supplement.SelectedMovingOpen

/-! Counting the two square-root charts for a monic moving hyperelliptic fibre.
At infinity the right side in the reciprocal chart is one in even degree
and zero in odd degree. -/
@[expose] public section

namespace Sarkozy.Target.MovingTrace
open Finset
variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p

noncomputable def squareRoots (a : K) : ℕ :=
  {y : K | y ^ 2 = a}.toFinset.card

/-- Affine solutions together with the fibre over infinity. The degree of the
monic equation is `S.card + 1`. -/
noncomputable def fibrePoints (S : Finset K) (x : K) : ℕ :=
  (∑ y, squareRoots ((∏ a ∈ S, (y-a)) * (y-x))) + squareRoots (p := p) (if Odd S.card then 1 else 0)

theorem fibre_trace (hp : p ≠ 2) (S : Finset K) (x : K) :
    (p : ℝ) + 1 - fibrePoints S x = -(p : ℝ) * tau p S x := by
  have sq (a : K) : (squareRoots a : ℝ) = (quadraticChar K a : ℝ) + 1 := by
    exact_mod_cast quadraticChar_card_sqrts ((ZMod.ringChar_zmod_n p).substr hp) a
  simp only [fibrePoints,Nat.cast_add,Nat.cast_sum,sq,sum_add_distrib,sum_const,
    card_univ,ZMod.card,nsmul_eq_mul,mul_one,tau,Int.cast_sum]
  have h : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ‹Fact p.Prime›.out.ne_zero
  split_ifs <;> simp <;> field_simp
  all_goals ring

/-- The point-count form of the local degree-one trace. -/
noncomputable def fibreTrace (S : Finset K) (x : K) : ℂ :=
  (((p : ℝ) + 1 - fibrePoints S x : ℝ) : ℂ)

end Sarkozy.Target.MovingTrace
