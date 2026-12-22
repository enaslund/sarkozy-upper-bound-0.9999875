module

public import Sarkozy.TargetDLK
public import Sarkozy.TraceMixing.Paley

/-! Interpolation of binary quadratics on the projective line, for the
elementary four-cycle argument. We sum over all coefficient triples. -/
@[expose] public section

namespace Sarkozy.DLK.Incidence

open Finset Sarkozy.Target

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

variable {p : ℕ} [Fact p.Prime]
abbrev Point (p : ℕ) := Option (ZMod p)
abbrev Quad (p : ℕ) := ZMod p × ZMod p × ZMod p

def det (a b : Point p) := wedge (projRep p a) (projRep p b)

theorem det_ne {a b : Point p} (h : a ≠ b) : det a b ≠ 0 := by
  cases a <;> cases b <;> simp_all [det, wedge, projRep, sub_eq_zero]

@[simp] theorem det_self (a : Point p) : det a a = 0 := by
  simp [det,wedge,mul_comm]

theorem det_swap (a b : Point p) : det b a = -det a b := by
  unfold det wedge
  ring

def value (q : Quad p) (x : Point p) : ZMod p :=
  let v := projRep p x
  q.1 * v.1^2 + q.2.1 * v.1 * v.2 + q.2.2 * v.2^2

/-- The coefficient triple of the product of the two indicated linear forms. -/
def factors (a b : Point p) : Quad p :=
  let u := projRep p a
  let v := projRep p b
  (u.2*v.2, -(u.1*v.2 + u.2*v.1), u.1*v.1)

theorem value_factors (a b x : Point p) : value (factors a b) x = det a x * det b x := by
  unfold value factors det wedge
  dsimp only
  ring

theorem value_add (q r : Quad p) (x : Point p) : value (q+r) x = value q x + value r x := by
  dsimp [value]; ring

theorem value_smul (s : ZMod p) (q : Quad p) (x : Point p) : value (s • q) x = s * value q x := by
  dsimp [value]; ring

def coordinate (a b c d : Point p) : ZMod p := (det b d * det c d) / (det b a * det c a)

def interpolate (a b c : Point p) (v : Quad p) : Quad p :=
  (v.1 / (det b a * det c a)) • factors b c +
  (v.2.1 / (det a b * det c b)) • factors a c +
  (v.2.2 / (det a c * det b c)) • factors a b

theorem value_interpolate (a b c d : Point p) (v : Quad p) :
    value (interpolate a b c v) d =
      coordinate a b c d * v.1 + coordinate b a c d * v.2.1 + coordinate c a b d * v.2.2 := by
  simp only [interpolate,value_add,value_smul,value_factors,coordinate,div_eq_mul_inv]
  ring

def evaluate (a b c : Point p) (q : Quad p) : Quad p := (value q a, value q b, value q c)

theorem eval_right_inverse {a b c : Point p} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    Function.RightInverse (interpolate a b c) (evaluate a b c) := by
  intro v
  simp [evaluate,value_interpolate,coordinate,det_ne ab,det_ne ab.symm,det_ne ac,det_ne ac.symm,
    det_ne bc,det_ne bc.symm]

noncomputable def evalEquiv {a b c : Point p} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : Quad p ≃ Quad p :=
  Equiv.ofBijective _ ((Fintype.bijective_iff_surjective_and_card _).mpr
    ⟨(eval_right_inverse ab ac bc).surjective,rfl⟩)

theorem value_of_three {a b c : Point p} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (d : Point p) (q : Quad p) :
    value q d = coordinate a b c d * value q a + coordinate b a c d * value q b +
      coordinate c a b d * value q c := by
  have e : interpolate a b c (evaluate a b c q) = q :=
    (evalEquiv ab ac bc).injective (eval_right_inverse ab ac bc _)
  exact (congrArg (fun t => value t d) e).symm.trans (value_interpolate _ _ _ _ _)

/-- The minus sign comes from the three reversed pairs in the denominators. -/
theorem coordinate_square {a b c d : Point p} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ad : a ≠ d) (bd : b ≠ d) (cd : c ≠ d) :
    ∃ u : ZMod p, u ≠ 0 ∧ -coordinate a b c d * coordinate b a c d * coordinate c a b d = u^2 := by
  refine ⟨(det a d * det b d * det c d)/(det a b * det a c * det b c), ?_, ?_⟩
  · exact div_ne_zero (mul_ne_zero (mul_ne_zero (det_ne ad) (det_ne bd)) (det_ne cd))
      (mul_ne_zero (mul_ne_zero (det_ne ab) (det_ne ac)) (det_ne bc))
  · simp only [coordinate,det_swap a b,det_swap a c,det_swap b c]
    ring

end Sarkozy.DLK.Incidence
