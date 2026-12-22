module

public import Supplement.FourCycleActionOrbit

/-! The principal-series multiplier on the projective line. For a matrix A,
write A vₓ = c(A,x) v_{Ax} in the paper's chart. The ratio det(A)/c(A,x)²
depends only on its projectivity and is multiplicative under composition. -/

@[expose] public section

namespace Sarkozy.DLK.Principal
open Sarkozy.Target

variable {p : ℕ} [Fact p.Prime]
local notation "P" => Option (ZMod p)
local notation "Γ" => ProjectiveGroup p
attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

noncomputable def lineScale (A : PlaneAut p) (x : P) : (ZMod p)ˣ :=
  (projectiveRep_image A x).choose

theorem scale_spec (A : PlaneAut p) (x : P) :
    A (projRep p x) = (lineScale A x : ZMod p) • projRep p (projectiveLinearAction p A x) :=
  (projectiveRep_image A x).choose_spec

private theorem scale_unique (x : P) {a b : (ZMod p)ˣ}
    (h : (a : ZMod p) • projRep p x = (b : ZMod p) • projRep p x) : a = b := by
  apply Units.ext
  cases x with
  | none => simpa [projRep, smul_eq_mul] using congrArg Prod.fst h
  | some x => simpa [projRep, smul_eq_mul] using congrArg Prod.snd h

theorem scale_eq {A : PlaneAut p} {x : P} {s : (ZMod p)ˣ}
    (h : A (projRep p x) = (s : ZMod p) • projRep p (projectiveLinearAction p A x)) :
    lineScale A x = s := scale_unique _ ((scale_spec A x).symm.trans h)

theorem scale_mul (A B : PlaneAut p) (x : P) :
    lineScale (A*B) x = lineScale A (projectiveLinearAction p B x) * lineScale B x := by
  apply scale_eq
  change A (B (projRep p x)) = _
  rw [scale_spec B x, map_smul, scale_spec A, smul_smul, map_mul]
  simp only [Units.val_mul, Equiv.Perm.mul_apply, mul_comm]

def detUnit (A : PlaneAut p) : (ZMod p)ˣ := Units.mk0 _ (wedgeDet_ne_zero A)

theorem detUnit_mul (A B : PlaneAut p) : detUnit (A*B) = detUnit A * detUnit B := by
  apply Units.ext
  exact wedge_linear A (B (1,0)) (B (0,1))

noncomputable def factor (A : PlaneAut p) (x : P) : (ZMod p)ˣ :=
  detUnit A / lineScale A x ^ 2

theorem factor_mul (A B : PlaneAut p) (x : P) :
    factor (A*B) x = factor A (projectiveLinearAction p B x) * factor B x := by
  simp only [factor, detUnit_mul, scale_mul, mul_pow, div_eq_mul_inv, mul_inv_rev]
  ac_rfl

theorem factor_scalar {A : PlaneAut p} (ha : projectiveLinearAction p A = 1) (x : P) :
    factor A x = 1 := by
  obtain ⟨s,hs⟩ := (projectiveLinearAction_eq_one_iff A).mp ha
  have hc : lineScale A x = s := by apply scale_eq; rw [ha]; exact hs _
  have hd : detUnit A = s^2 := by
    apply Units.ext
    change wedge (A (1,0)) (A (0,1)) = _
    simp [hs, wedge, smul_eq_mul, pow_two]
  simp only [factor, hc, hd, div_self']

theorem factor_congr {A B : PlaneAut p} (h : projectiveLinearAction p A = projectiveLinearAction p B)
    (x : P) : factor A x = factor B x := by
  have hker : projectiveLinearAction p (A*B⁻¹) = 1 := by simp only [map_mul, map_inv, h, mul_inv_cancel]
  have hc := factor_mul (A*B⁻¹) B x
  rwa [inv_mul_cancel_right, factor_scalar hker, one_mul] at hc

noncomputable def multiplier (g : Γ) (x : P) : (ZMod p)ˣ := factor g.property.choose x

theorem multiplier_lift {g : Γ} {A : PlaneAut p} (h : projectiveLinearAction p A = g.val)
    (x : P) : multiplier g x = factor A x := factor_congr (g.property.choose_spec.trans h.symm) x

theorem multiplier_mul (g h : Γ) (x : P) :
    multiplier (g*h) x = multiplier g (h.val x) * multiplier h x := by
  let A := g.property.choose
  let B := h.property.choose
  have hg : projectiveLinearAction p A = g.val := g.property.choose_spec
  have hh : projectiveLinearAction p B = h.val := h.property.choose_spec
  rw [multiplier_lift (A := A*B) (by rw [map_mul, hg, hh]; rfl), factor_mul, hh,
    multiplier_lift hg, multiplier_lift hh]

theorem multiplier_one (x : P) : multiplier (1 : Γ) x = 1 :=
  (multiplier_lift (A := 1) (map_one _) x).trans (factor_scalar (map_one _) x)

end Sarkozy.DLK.Principal
