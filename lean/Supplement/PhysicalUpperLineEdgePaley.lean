module

public import Supplement.PhysicalUpperLineEdgeProjection

/-! Exact reduction of the strict edge covariance to the one-prime
Paley convolution of two conditional expectations. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.LineEdge
open Finset Sarkozy.Recentering Sarkozy.NormBoundsPaper
variable {p : ℕ} [Fact p.Prime] {X : Type} [Fintype X]

noncomputable def conv (v : ZMod p → ℝ) (a : ZMod p) := ∑ b,kP p (b-a)*v b

theorem conv_norm (h3 : p%4=3) (v : ZMod p → ℝ) (hv : (FiniteLaw.uniform _).expect v=0) :
    nrm (FiniteLaw.uniform _) (conv v)=rho p*nrm (FiniteLaw.uniform _) v := by
  have hp : (p:ℝ)≠0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [FiniteLaw.expect_uniform,ZMod.card,div_eq_zero_iff] at hv
  have H := NormBoundsPaper2.paley_norm h3 v (hv.resolve_right hp)
  have e (g : ZMod p → ℝ) : ip (FiniteLaw.uniform _) g g=(∑ z,g z^2)/(p:ℝ) := by
    simp only [ip,FiniteLaw.expect_uniform,ZMod.card,pow_two]
  have hρ : rho p^2=((p:ℝ)+1)/((p:ℝ)-1)^2 := Real.sq_sqrt (div_nonneg (by positivity) (sq_nonneg _))
  have hh : nrm (FiniteLaw.uniform _) (conv v)^2=(rho p*nrm (FiniteLaw.uniform _) v)^2 := by
    rw [mul_pow,nrm_sq,nrm_sq,e,e,hρ]
    dsimp only [conv]
    rw [H];ring
  exact (sq_eq_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp hh

theorem conv_fiber (m : FiniteLaw X) (t : X → ZMod p) (g : X → ℝ) (a : ZMod p) :
    m.expect (fun y => g y*kernel a (t y))=conv (component m t g) a := by
  have he := (component_pair m t g (kernel a)).symm
  change _ = ip (FiniteLaw.uniform _) (component m t g) (kernel a) at he
  change ip m g (kernel a ∘ t)=_
  rw [he,ip,FiniteLaw.expect_uniform,ZMod.card]
  have hp : (p:ℝ)≠0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [div_eq_iff hp]
  unfold conv
  rw [sum_mul]
  apply sum_congr rfl
  intro b _
  unfold kernel
  ring

theorem factor (m : FiniteLaw X) (s t : X → ZMod p) (ht : UniformAt m t) (hp : p≠2) (f g : X → ℝ) :
    (law m s t ht hp).expect (fun z => f z.1*g z.2)=
      ip (FiniteLaw.uniform _) (component m s f) (conv (component m t g)) := by
  rw [component_pair]
  change (∑ z : X×X,weight m s t z*(f z.1*g z.2))=_
  rw [Fintype.sum_prod_type]
  change (∑ x,∑ y,weight m s t (x,y)*(f x*g y))=∑ x,m.weight x*(f x*conv (component m t g) (s x))
  apply sum_congr rfl
  intro x _
  rw [←conv_fiber,FiniteLaw.expect,mul_sum]
  simp only [mul_sum]
  apply sum_congr rfl
  intro y _
  unfold weight
  ring

/-- Every centered ordered form is controlled by the conditional components
on precisely the two labels of the directed edge. -/
theorem ordered (m : FiniteLaw X) (s t : X → ZMod p) (ht : UniformAt m t) (h3 : p%4=3)
    (f g : X → ℝ) (hg : m.expect g=0) :
    |(law m s t ht (by omega)).expect (fun z => f z.1*g z.2)| ≤
      rho p*(nrm (FiniteLaw.uniform _) (component m s f)*nrm (FiniteLaw.uniform _) (component m t g)) := by
  rw [factor]
  apply (abs_ip_le _ _ _).trans
  rw [conv_norm h3 _ ((component_mean m t g).trans hg)]
  exact le_of_eq (by ring)

end Sarkozy.RecordInduction.UpperRepair.LineEdge
