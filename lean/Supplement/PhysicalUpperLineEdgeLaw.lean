module

public import Supplement.PhysicalUpperRecordsMixture
public import Sarkozy.NormBoundsPaper2.PrimeBounds
public import Sarkozy.F7Repair.Law

/-! A strict Paley edge can be imposed directly on the desired full half
marginal whenever its two designated labels are individually uniform. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.LineEdge

open Finset Sarkozy.NormBoundsPaper Sarkozy.Recentering Sarkozy.F7Repair
variable {p : ℕ} [Fact p.Prime] {X : Type} [Fintype X]
variable (m : FiniteLaw X) (s t : X → ZMod p)

def UniformAt (u : X → ZMod p) := ∀ f : ZMod p → ℝ,m.expect (f ∘ u)=(FiniteLaw.uniform _).expect f

noncomputable def kernel (a b : ZMod p) : ℝ := (p:ℝ)*kP p (b-a)

theorem kernel_nonneg (a b : ZMod p) : 0≤kernel a b := by
  unfold kernel kP
  split <;> first | exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg (by norm_num) (sub_nonneg.mpr p_gt_one.le)) | positivity

theorem row (ht : UniformAt m t) (hp : p≠2) (a : ZMod p) : m.expect (fun y => kernel a (t y))=1 := by
  rw [show (fun y => kernel a (t y))=kernel a ∘ t from rfl,ht,FiniteLaw.expect_uniform]
  simp only [kernel,←mul_sum,NormBoundsPaper2.sum_shift,sum_kP hp,mul_one,ZMod.card]
  exact div_self (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)

theorem col (hs : UniformAt m s) (hp : p≠2) (b : ZMod p) : m.expect (fun x => kernel (s x) b)=1 := by
  rw [show (fun x => kernel (s x) b)=(fun a => kernel a b) ∘ s from rfl,hs,FiniteLaw.expect_uniform]
  simp only [kernel,←mul_sum,NormBoundsPaper2.sum_shift',sum_kP hp,mul_one,ZMod.card]
  exact div_self (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)

noncomputable def weight (z : X × X) := m.weight z.1*(m.weight z.2*kernel (s z.1) (t z.2))

theorem sum_row (ht : UniformAt m t) (hp : p≠2) (x : X) : (∑ y,weight m s t (x,y))=m.weight x := by
  simp only [weight,←mul_sum]
  exact (congrArg (m.weight x * ·) (row m t ht hp (s x))).trans (mul_one _)

theorem sum_col (hs : UniformAt m s) (hp : p≠2) (y : X) : (∑ x,weight m s t (x,y))=m.weight y := by
  have eq x : weight m s t (x,y)=m.weight y*(m.weight x*kernel (s x) (t y)) := by unfold weight;ring
  simp only [eq,←mul_sum]
  exact (congrArg (m.weight y * ·) (col m s hs hp (t y))).trans (mul_one _)

noncomputable def law (ht : UniformAt m t) (hp : p≠2) : FiniteLaw (X × X) where
  weight := weight m s t
  nonneg z := mul_nonneg (m.nonneg _) (mul_nonneg (m.nonneg _) (kernel_nonneg ..))
  total := by rw [Fintype.sum_prod_type];simp only [sum_row m s t ht hp,m.total]

theorem marginals (hs : UniformAt m s) (ht : UniformAt m t) (hp : p≠2) (x : X) :
    mX (law m s t ht hp) x=m.weight x ∧ mY (law m s t ht hp) x=m.weight x :=
  ⟨sum_row m s t ht hp x,sum_col m s t hs hp x⟩

theorem accepts (ht : UniformAt m t) (hp : p≠2) (x y : X) (h : (law m s t ht hp).weight (x,y)≠0) :
    quadraticChar (ZMod p) (t y-s x)=1 := by
  by_contra bad
  apply h
  change m.weight x*(m.weight y*((p:ℝ)*(if quadraticChar (ZMod p) (t y-s x)=1 then 2/((p:ℝ)-1) else 0)))=0
  rw [ite_eq_right bad,mul_zero,mul_zero,mul_zero]

/-- Uniform-coordinate conditional expectations written on the field itself. -/
noncomputable def component (u : X → ZMod p) (f : X → ℝ) (a : ZMod p) :=
  (p:ℝ)*m.expect (fun x => if u x=a then f x else 0)

theorem component_pair (u : X → ZMod p) (f : X → ℝ) (g : ZMod p → ℝ) :
    ip (FiniteLaw.uniform _) (component m u f) g=ip m f (g ∘ u) := by
  classical
  have hp : (p:ℝ)≠0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have w (a : ZMod p) : (FiniteLaw.uniform (ZMod p)).weight a*(p:ℝ)=1 := by
    change (Fintype.card (ZMod p):ℝ)⁻¹*(p:ℝ)=1
    rw [ZMod.card];field_simp
  unfold ip FiniteLaw.expect component
  simp only [FiniteLaw.expect,Function.comp_apply]
  have eq (a : ZMod p) : (FiniteLaw.uniform _).weight a*((p:ℝ)*(∑ x,m.weight x*(if u x=a then f x else 0))*g a)=
      ∑ x,if u x=a then m.weight x*(f x*g a) else 0 := by
    rw [←mul_assoc,←mul_assoc,w,one_mul,sum_mul]
    apply sum_congr rfl
    intro x _
    split <;> simp_all only [mul_zero,zero_mul,mul_assoc]
  simp_rw [eq]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp


end Sarkozy.RecordInduction.UpperRepair.LineEdge
