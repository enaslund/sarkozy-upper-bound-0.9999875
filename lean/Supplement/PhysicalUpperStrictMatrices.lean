module

public import Supplement.PhysicalUpperStrictPrimeComparison
public import Sarkozy.NormBoundsPaper2.PrimeBounds
public import Sarkozy.NormBoundsPaper2.Sectors

/-! Physical prime comparisons as coupling matrices for the upper-block lift. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Strict
open Finset Matrix Sarkozy.Cuts Sarkozy.Recentering Sarkozy.F7Repair Sarkozy.SignedGram
open scoped BigOperators

variable {p : ℕ} [Fact p.Prime] [Nonempty (Full (ZMod p))] [Nonempty (Half (ZMod p))]

omit [Nonempty (Half (ZMod p))] in
noncomputable def oldPair (p : ℕ) [Fact p.Prime] [Nonempty (Full (ZMod p))] :
    FiniteLaw (Half (ZMod p) × Half (ZMod p)) :=
  (FiniteLaw.uniform (Full (ZMod p))).map (fun z => (readFull 0 z,readFull 1 z))

noncomputable def matrixOf {X : Type} [Fintype X] (P : FiniteLaw (X × X)) : Matrix X X ℝ :=
  fun x y => P.weight (x,y)

theorem matrix_form {X : Type} [Fintype X] (P : FiniteLaw (X × X)) (f g : X → ℝ) :
    f ⬝ᵥ ((matrixOf P) *ᵥ g)=pairForm P Prod.fst Prod.snd f g := by
  rw [pairForm_apply]
  unfold FiniteLaw.expect; rw [Fintype.sum_prod_type]
  simp only [dotProduct,Matrix.mulVec,matrixOf,mul_sum]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

omit [Nonempty (Half (ZMod p))] in
theorem old_matrix (f g : Half (ZMod p) → ℝ) :
    f ⬝ᵥ ((matrixOf (oldPair p)) *ᵥ g)=oldForm f g := by
  rw [matrix_form,pairForm_apply,oldPair,FiniteLaw.expect_map]
  rfl

theorem nrm_sum {X : Type} [Fintype X] (μ : FiniteLaw X) (f : X → ℝ) :
    √(∑ x,μ.weight x*f x^2)=nrm μ f := by unfold nrm ip FiniteLaw.expect; simp only [pow_two]

theorem weights_of_marginals {X : Type} [Fintype X] [DecidableEq X] (P : FiniteLaw (X × X)) (μ : FiniteLaw X)
    (h : ∀ f : X → ℝ, P.expect (fun x => f x.1)=μ.expect f ∧ P.expect (fun x => f x.2)=μ.expect f) (a : X) :
    (∑ b, matrixOf P a b)=μ.weight a ∧ (∑ b,matrixOf P b a)=μ.weight a := by
  have h' := h (fun x => if x=a then 1 else 0)
  rw [F7Repair.expect_fst P (fun x => if x=a then 1 else 0),F7Repair.expect_snd P (fun x => if x=a then 1 else 0)] at h'
  change (margX P).weight a=μ.weight a ∧ (margY P).weight a=μ.weight a
  simpa only [FiniteLaw.expect,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true] using h'

theorem old_coupling (a : Half (ZMod p)) :
    (∑ b,matrixOf (oldPair p) a b)=(FiniteLaw.uniform _).weight a ∧
    (∑ b,matrixOf (oldPair p) b a)=(FiniteLaw.uniform _).weight a := by
  apply weights_of_marginals
  intro f
  simp only [oldPair,FiniteLaw.expect_map,Function.comp_def,old_chart_marginal,and_self]

omit [Nonempty (Full (ZMod p))] in
theorem new_coupling (φ : Pattern) (hp : 2^47≤p) (h3 : p%4=3) (a : Half (ZMod p)) :
    (∑ b,matrixOf (repaired φ hp h3) a b)=(FiniteLaw.uniform _).weight a ∧
    (∑ b,matrixOf (repaired φ hp h3) b a)=(FiniteLaw.uniform _).weight a :=
  weights_of_marginals _ _ (repaired_marginals φ hp h3) a

/-- Coarse full centered norms suffice for sectors involving more than one prime. -/
theorem matrix_norms (φ : Pattern) (hp : 2^47≤p) (h3 : p%4=3) (r : ℝ)
    (hr : (√(p:ℝ))⁻¹ ≤ r) :
    CentredNorm (FiniteLaw.uniform _).weight (matrixOf (repaired φ hp h3)) (3*r) ∧
    CentredNorm (FiniteLaw.uniform _).weight (matrixOf (oldPair p)) r := by
  let q := (√(p:ℝ))⁻¹
  let μ := FiniteLaw.uniform (Half (ZMod p))
  have q₀ : 0≤q := by dsimp [q]; positivity
  have r₀ := q₀.trans hr
  obtain ⟨_,_,_,_,_,_,hc,ho⟩ := Prices.gates_with_norms q₀ (Prices.physical_radius p hp)
  constructor
  · apply Sarkozy.NormBoundsPaper2.centredNorm_of_form μ.nonneg (fun a b => (repaired φ hp h3).nonneg (a,b))
      (fun a => (new_coupling φ hp h3 a).1) (fun a => (new_coupling φ hp h3 a).2) (by positivity)
    intro f g hf hg
    change |f ⬝ᵥ ((matrixOf (repaired φ hp h3)) *ᵥ g)| ≤ _
    rw [matrix_form (repaired φ hp h3) f g,nrm_sum μ f,nrm_sum μ g]
    apply (corrected φ hp h3 f g hf hg).2.2.trans
    rw [←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (nrm_nonneg μ g)
    apply mul_le_mul_of_nonneg_right _ (nrm_nonneg μ f)
    exact (mul_le_mul_of_nonneg_right hc q₀).trans (mul_le_mul_of_nonneg_left hr (by norm_num))
  · apply Sarkozy.NormBoundsPaper2.centredNorm_of_form μ.nonneg (fun a b => (oldPair p).nonneg (a,b))
      (fun a => (old_coupling a).1) (fun a => (old_coupling a).2) r₀
    intro f g hf hg
    change |f ⬝ᵥ ((matrixOf (oldPair p)) *ᵥ g)| ≤ _
    rw [old_matrix (p:=p) f g,nrm_sum μ f,nrm_sum μ g]
    apply (old_bound (by omega : 90≤p) f g hf hg).trans
    rw [old_eq hp]
    apply mul_le_mul_of_nonneg_right _ (nrm_nonneg μ g)
    apply mul_le_mul_of_nonneg_right _ (nrm_nonneg μ f)
    exact ((mul_le_mul_of_nonneg_right ho q₀).trans_eq (one_mul q)).trans hr

end Sarkozy.RecordInduction.UpperRepair.Nine.Strict
