module

public import Supplement.PhysicalUpperLineEdgeLaw

/-! The price of a single directed edge on the symmetric and skew forms
uses the angle between the two coordinate subspaces of the old half. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.LineEdge

open Finset Sarkozy.Recentering
variable {p : ℕ} [Fact p.Prime] {X : Type} [Fintype X]

theorem nrm_sq {Y : Type} [Fintype Y] (ν : FiniteLaw Y) (f : Y → ℝ) :
    nrm ν f^2=ip ν f f := Real.sq_sqrt (ν.expect_nonneg fun x => mul_self_nonneg (f x))

theorem component_mean (m : FiniteLaw X) (s : X → ZMod p) (f : X → ℝ) :
    (FiniteLaw.uniform _).expect (component m s f)=m.expect f := by
  simpa only [ip, Function.comp_apply,mul_one] using component_pair m s f (fun _ => 1)

theorem lift_square (m : FiniteLaw X) (s : X → ZMod p) (hs : UniformAt m s) (a : ZMod p → ℝ) :
    ip m (a ∘ s) (a ∘ s)=nrm (FiniteLaw.uniform _) a^2 := by
  rw [nrm_sq]
  exact hs (fun z => a z*a z)

def CoordinateAngle (m : FiniteLaw X) (s t : X → ZMod p) (κ : ℝ) : Prop :=
  ∀ u v : ZMod p → ℝ,(FiniteLaw.uniform _).expect u=0 → (FiniteLaw.uniform _).expect v=0 →
    |ip m (u ∘ s) (v ∘ t)| ≤ κ*(nrm (FiniteLaw.uniform _) u*nrm (FiniteLaw.uniform _) v)

/-- The synthesis map of the two almost orthogonal coordinate spaces has
squared norm at most 1+κ. Its adjoint gives the same bound for the two
conditional expectations. -/
theorem component_squares (m : FiniteLaw X) (s t : X → ZMod p) (hs : UniformAt m s)
    (ht : UniformAt m t) {κ : ℝ} (hk : 0≤κ) (angle : CoordinateAngle m s t κ)
    (f : X → ℝ) (hf : m.expect f=0) :
    nrm (FiniteLaw.uniform _) (component m s f)^2+nrm (FiniteLaw.uniform _) (component m t f)^2 ≤
      (1+κ)*nrm m f^2 := by
  let U := FiniteLaw.uniform (ZMod p)
  let u := component m s f
  let v := component m t f
  let a := nrm U u
  let b := nrm U v
  let g := fun x => u (s x)+v (t x)
  have hpair : ip m g f = a^2+b^2 := by
    change ip m (fun x => (u ∘ s) x+(v ∘ t) x) f=_
    rw [ip_add_left,ip_comm m _ f,ip_comm m _ f,←component_pair,←component_pair]
    exact congrArg₂ (·+·) (nrm_sq U u).symm (nrm_sq U v).symm
  have hangle := angle u v ((component_mean m s f).trans hf) ((component_mean m t f).trans hf)
  have hg : nrm m g^2 ≤ (1+κ)*(a^2+b^2) := by
    rw [nrm_sq]
    change ip m (fun x => (u ∘ s) x+(v ∘ t) x) g ≤ _
    rw [ip_add_left,ip_comm m _ g,ip_comm m _ g]
    change ip m (fun x => (u ∘ s) x+(v ∘ t) x) (u ∘ s)+
      ip m (fun x => (u ∘ s) x+(v ∘ t) x) (v ∘ t) ≤ _
    rw [ip_add_left,ip_add_left,ip_comm m (v ∘ t) (u ∘ s),lift_square m s hs,lift_square m t ht]
    change a^2+ip m (u ∘ s) (v ∘ t)+(ip m (u ∘ s) (v ∘ t)+b^2) ≤ _
    change |ip m (u ∘ s) (v ∘ t)| ≤ κ*(a*b) at hangle
    nlinarith only [(abs_le.mp hangle).2,mul_nonneg hk (sq_nonneg (a-b))]
  have cs := abs_ip_le m g f
  rw [hpair,abs_of_nonneg (add_nonneg (sq_nonneg a) (sq_nonneg b))] at cs
  have cs2 := pow_le_pow_left₀ (add_nonneg (sq_nonneg a) (sq_nonneg b)) cs 2
  rw [mul_pow] at cs2
  have h := cs2.trans (mul_le_mul_of_nonneg_right hg (sq_nonneg (nrm m f)))
  change a^2+b^2 ≤ _
  by_cases hn : a^2+b^2=0
  · rw [hn]; exact mul_nonneg (by linarith) (sq_nonneg _)
  have hpos := lt_of_le_of_ne (add_nonneg (sq_nonneg a) (sq_nonneg b)) (Ne.symm hn)
  apply le_of_mul_le_mul_right (a:=a^2+b^2) _ hpos
  nlinarith only [h]

end Sarkozy.RecordInduction.UpperRepair.LineEdge
