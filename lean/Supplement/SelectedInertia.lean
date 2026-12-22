module

public import Supplement.SelectedCurveTrace
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.RingTheory.Nilpotent.Basic

/-! The top-cohomology calculation in §15 for a nonempty Kummer twist.
One inertia element at a twisting root suffices, including when the two
moving root sets overlap. -/
@[expose] public section

namespace Sarkozy.Target.MovingTrace

open scoped TensorProduct

section
variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

theorem tensor_unipotent (u : Module.End ℂ V) (v : Module.End ℂ W)
    (hu : IsNilpotent (u - 1)) (hv : IsNilpotent (v - 1)) :
    IsNilpotent (TensorProduct.map u v - 1) := by
  let L := Module.End.rTensorAlgHom ℂ V W
  let R := Module.End.lTensorAlgHom ℂ W V
  have commute (a : Module.End ℂ V) (b : Module.End ℂ W) : Commute (L a) (R b) := by
    change (a.rTensor W).comp (b.lTensor V) = (b.lTensor V).comp (a.rTensor W)
    simp
  have prod : TensorProduct.map u v = L u * R v := by
    change TensorProduct.map u v = (u.rTensor W).comp (v.lTensor V)
    simp
  have h : L u * R v - 1 = L (u - 1) * R v + R (v - 1) := by
    simp only [map_sub,map_one,sub_mul,one_mul]
    abel
  rw [prod,h]
  apply Commute.isNilpotent_add
  · apply (commute _ _).mul_left
    rw [map_sub,map_one]
    exact (Commute.refl _).sub_right (Commute.one_right _)
  · exact (commute _ _).isNilpotent_mul_right (hu.map L)
  · exact hv.map R

/-- A geometric coinvariant projection is invariant under inertia. When a
Kummer element has sign minus one, invariance makes its untwisted action
act by minus one on the quotient. A unipotent action admits no such quotient. -/
theorem top_zero_of_inertia {top : ℕ} (u : Module.End ℂ V) (hu : IsNilpotent (u - 1))
    (q : V →ₗ[ℂ] (Fin top → ℂ)) (surj : Function.Surjective q)
    (sign : ∀ x, q (u x) = -q x) : top = 0 := by
  obtain ⟨n,hn⟩ := hu
  have hp (k : ℕ) (x : V) : q (((u-1)^k) x) = ((-2:ℂ)^k) • q x := by
    induction k generalizing x with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,Module.End.mul_apply,ih,LinearMap.sub_apply,Module.End.one_apply,map_sub,sign]
      rw [pow_succ,mul_smul]
      congr 1
      module
  have zero (x : V) : q x = 0 := by
    have h := hp n x
    rw [hn] at h
    simp only [LinearMap.zero_apply,map_zero] at h
    exact (smul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ (by norm_num))
  by_contra ht
  obtain ⟨x,hx⟩ := surj (fun _ => 1)
  have h := congrFun (hx.symm.trans (zero x)) (⟨0,Nat.pos_of_ne_zero ht⟩ : Fin top)
  norm_num at h
end

end Sarkozy.Target.MovingTrace
