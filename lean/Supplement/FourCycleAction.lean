module

public import Supplement.FourCycleMatrixBridge

/-!
# The projective permutation action on the four-cycle matrix

We use the paper's chart `Option (ZMod p)` throughout. In this chart the image
of the linear automorphisms of the plane gives the projective linear group.
Each of the four entries of a pair of pairs occurs twice in the four-wedge
product, so changing homogeneous representatives contributes a square.
-/

@[expose] public section

open Finset Matrix

namespace Sarkozy.DLK

open Sarkozy.Target

-- Use the finite field’s canonical subtraction in the wedge.
attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

variable {p : ℕ} [Fact p.Prime]

abbrev PlaneAut (p : ℕ) [Fact p.Prime] :=
  (ZMod p × ZMod p) ≃ₗ[ZMod p] (ZMod p × ZMod p)

/-- Read the finite chart coordinate of a vector, with the horizontal line at infinity. -/
def linePoint (v : ZMod p × ZMod p) : Option (ZMod p) :=
  if v.2 = 0 then none else some (v.1 / v.2)

theorem linePoint_projRep (x : Option (ZMod p)) : linePoint (projRep p x) = x := by
  cases x <;> simp [linePoint, projRep]

theorem projRep_ne_zero (x : Option (ZMod p)) : projRep p x ≠ 0 := by
  cases x <;> simp [projRep, Prod.ext_iff]

theorem linePoint_smul (c : ZMod p) (hc : c ≠ 0) (v : ZMod p × ZMod p) :
    linePoint (c • v) = linePoint v := by
  by_cases h : v.2 = 0 <;> simp [linePoint, smul_eq_mul, hc, h]
  field_simp

theorem projRep_linePoint (v : ZMod p × ZMod p) (hv : v ≠ 0) :
    ∃ u : (ZMod p)ˣ, projRep p (linePoint v) = (u : ZMod p) • v := by
  by_cases h : v.2 = 0
  · have hx : v.1 ≠ 0 := fun hh => hv (Prod.ext hh h)
    refine ⟨(Units.mk0 v.1 hx)⁻¹, ?_⟩
    ext <;> simp [linePoint, h, hx, projRep, smul_eq_mul]
  · refine ⟨(Units.mk0 v.2 h)⁻¹, ?_⟩
    ext <;> simp [linePoint, h, projRep, div_eq_mul_inv, smul_eq_mul, mul_comm]

def linearPoint (g : PlaneAut p) (x : Option (ZMod p)) : Option (ZMod p) :=
  linePoint (g (projRep p x))

theorem linearPoint_comp (g h : PlaneAut p) (x : Option (ZMod p)) :
    linearPoint g (linearPoint h x) = linearPoint (g * h) x := by
  obtain ⟨u, hu⟩ := projRep_linePoint (h (projRep p x)) ((h.map_ne_zero_iff).mpr (projRep_ne_zero x))
  change linePoint (g (projRep p (linePoint (h (projRep p x))))) = linePoint (g (h (projRep p x)))
  rw [hu, map_smul, linePoint_smul _ u.ne_zero]

/-- Linear automorphisms acting on the paper's projective line in its chosen chart. -/
def projectiveLinearAction (p : ℕ) [Fact p.Prime] :
    PlaneAut p →* Equiv.Perm (Option (ZMod p)) where
  toFun g := {
    toFun := linearPoint g
    invFun := linearPoint g⁻¹
    left_inv x := by rw [linearPoint_comp, inv_mul_cancel]; exact linePoint_projRep x
    right_inv x := by rw [linearPoint_comp, mul_inv_cancel]; exact linePoint_projRep x }
  map_one' := Equiv.ext fun x => linePoint_projRep x
  map_mul' g h := Equiv.ext fun x => (linearPoint_comp g h x).symm

/-- The projective linear group as its faithful image on the projective line. -/
abbrev ProjectiveGroup (p : ℕ) [Fact p.Prime] := (projectiveLinearAction p).range

/-- Permutation representation of the projective group on ordered distinct pairs. -/
def projectivePairAction (p : ℕ) [Fact p.Prime] :
    ProjectiveGroup p →* Equiv.Perm (distinctPairs p) where
  toFun g := projectivePairPerm g.val
  map_one' := Equiv.ext fun _ => rfl
  map_mul' _ _ := Equiv.ext fun _ => rfl

/-- Determinant multiplier of the alternating form in the paper's coordinates. -/
def wedgeDet (g : PlaneAut p) : ZMod p := wedge (g (1,0)) (g (0,1))

theorem wedge_linear (g : PlaneAut p) (v w : ZMod p × ZMod p) :
    wedge (g v) (g w) = wedgeDet g * wedge v w := by
  have expand (z : ZMod p × ZMod p) : g z = z.1 • g (1,0) + z.2 • g (0,1) := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp [smul_eq_mul]
  rw [expand v, expand w]
  simp [wedgeDet, wedge, smul_eq_mul]
  ring

theorem wedgeDet_ne_zero (g : PlaneAut p) : wedgeDet g ≠ 0 := by
  have hh := wedge_linear g.symm (g (1, 0)) (g (0, 1))
  simp only [LinearEquiv.symm_apply_apply] at hh
  change 1 * 1 - 0 * 0 = wedgeDet g.symm * wedgeDet g at hh
  intro h
  simp only [h, mul_zero, one_mul, sub_zero, one_ne_zero] at hh

private theorem wedge_smul (a b : ZMod p) (v w : ZMod p × ZMod p) :
    wedge (a • v) (b • w) = a * b * wedge v w := by
  simp [wedge, smul_eq_mul]
  ring

/-- In the four-wedge product every representative occurs with even total
degree. Four independent nonzero rescalings preserve the character, including
when the product itself vanishes. -/
theorem fourCycleMatrix_rescale (a b c d : Option (ZMod p)) (u v w t : (ZMod p)ˣ) :
    let A := (u : ZMod p) • projRep p a
    let B := (v : ZMod p) • projRep p b
    let C := (w : ZMod p) • projRep p c
    let D := (t : ZMod p) • projRep p d
    quadraticChar (ZMod p) (wedge C A * wedge C B * (wedge D A * wedge D B)) =
      fourCycleMatrix p (a,b) (c,d) := by
  dsimp only
  simp only [wedge_smul]
  let k : ZMod p := u * v * w * t
  have hk : k ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero u.ne_zero v.ne_zero) w.ne_zero) t.ne_zero
  let q := wedge (projRep p c) (projRep p a) * wedge (projRep p c) (projRep p b) *
    (wedge (projRep p d) (projRep p a) * wedge (projRep p d) (projRep p b))
  calc
    _ = quadraticChar (ZMod p) (k^2 * q) := by congr 1; dsimp [k, q]; ring
    _ = _ := by rw [map_mul, quadraticChar_sq_one' hk, one_mul]; rfl

/-- Simultaneous projective transformations preserve the four-cycle kernel even
when two entries coincide or a point is at infinity. -/
theorem fourCycleMatrix_projective (bG : ProjectiveGroup p)
    (a b c d : Option (ZMod p)) :
    fourCycleMatrix p (bG.val a, bG.val b) (bG.val c, bG.val d) =
      fourCycleMatrix p (a,b) (c,d) := by
  obtain ⟨g, hA⟩ := bG.property
  rw [← hA]
  have rep (x : Option (ZMod p)) : ∃ u : (ZMod p)ˣ,
      projRep p (projectiveLinearAction p g x) = (u : ZMod p) • g (projRep p x) :=
    projRep_linePoint _ (g.map_ne_zero_iff.mpr (projRep_ne_zero x))
  obtain ⟨ua, ha⟩ := rep a
  obtain ⟨ub, hb⟩ := rep b
  obtain ⟨uc, hc⟩ := rep c
  obtain ⟨ud, hd⟩ := rep d
  let k : ZMod p := ua * ub * uc * ud * wedgeDet g ^ 2
  have hk : k ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ua.ne_zero ub.ne_zero) uc.ne_zero) ud.ne_zero)
      (pow_ne_zero _ (wedgeDet_ne_zero g))
  unfold fourCycleMatrix
  rw [ha, hb, hc, hd]
  simp only [wedge_smul, wedge_linear]
  set t := wedge (projRep p c) (projRep p a) * wedge (projRep p c) (projRep p b) *
    (wedge (projRep p d) (projRep p a) * wedge (projRep p d) (projRep p b))
  calc
    _ = quadraticChar (ZMod p) (k ^ 2 * t) := by congr 1; dsimp [k, t]; ring
    _ = quadraticChar (ZMod p) t := by rw [map_mul, quadraticChar_sq_one' hk, one_mul]

/-- The complexified four-cycle matrix intertwines every element of the actual
ordered-pair permutation representation. -/
theorem fourCycleMat_commutes (g : ProjectiveGroup p) :
    Commute ((fourCycleMat p).map Complex.ofReal)
      (Matrix.permMatrixHom (R := ℂ) (projectivePairAction p g)) := by
  change _ * (projectivePairAction p g).symm.toPEquiv.toMatrix =
    (projectivePairAction p g).symm.toPEquiv.toMatrix * _
  rw [PEquiv.mul_toMatrix_toPEquiv, PEquiv.toMatrix_toPEquiv_mul]
  ext x z
  change (fourCycleMatrix p x.val (g.val z.val.1, g.val z.val.2) : ℂ) =
    (fourCycleMatrix p (g.val.symm x.val.1, g.val.symm x.val.2) z.val : ℂ)
  simpa using congrArg (fun n : ℤ => (n : ℂ))
    (fourCycleMatrix_projective g (g.val.symm x.val.1) (g.val.symm x.val.2) z.val.1 z.val.2)

end Sarkozy.DLK
