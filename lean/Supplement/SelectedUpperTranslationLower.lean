module

public import Supplement.SelectedUpperLayerTranslation
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! Lower quadratic forms split between the simultaneous-translation invariants
and their orthogonal complement. The constant/centred coupling is confined to the
invariant subspace of the physical cut. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.Layer

open Finset Sarkozy.Labellings Sarkozy.SpectralD Sarkozy.InfluenceGlue Sarkozy.Spectral
open scoped InnerProductSpace BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V] (D : Cuts.SpecData V) {p : ℕ} [Fact p.Prime]

def invariantSubmodule : Submodule ℝ (EuclideanSpace ℝ (D.cut.Half → ZMod p)) where
  carrier := {v | Invariant D v}
  zero_mem' _ _ := rfl
  add_mem' {a b} ha hb c x := by simp only [PiLp.add_apply,ha c x,hb c x]
  smul_mem' t a ha c x := by simp only [PiLp.smul_apply,ha c x]

theorem one_invariant (hne : (injLabellings (ZMod p) D.G).Nonempty) : Invariant D (cutOne D hne) := by
  intro c x
  simp only [cutOne,l2Map_ofLp,weight_shift]

theorem cut_invariant (hne : (injLabellings (ZMod p) D.G).Nonempty)
    (v : EuclideanSpace ℝ (D.cut.Half → ZMod p)) (hv : Invariant D v) :
    Invariant D (cutOp D hne v) := by
  intro c x
  unfold cutOp
  simp only [kernelOp_ofLp]
  let e := (Cx.shiftEquiv (U:=D.cut.Half) c).symm
  rw [←e.sum_comp]
  apply sum_congr rfl
  intro y _
  change √((D.halfLaw hne).weight (fun j => x j+c)) * (D.cutK (fun j => x j+c) (fun j => y j+c) / D.cutZ hne) *
      √((D.halfLaw hne).weight (fun j => y j+c)) * v.ofLp (fun j => y j+c) = _
  rw [weight_shift,weight_shift,Cx.cutK_shift,hv]

theorem lower_by_sector (hne : (injLabellings (ZMod p) D.G).Nonempty) (g : ℝ)
    (invariant : ∀ v, Invariant D v → -g*‖v‖^2 ≤ ⟪v,cutOp D hne v⟫_ℝ)
    (centered : ∀ v, ⟪cutOne D hne,v⟫_ℝ=0 → -g*‖v‖^2 ≤ ⟪v,cutOp D hne v⟫_ℝ)
    (v : EuclideanSpace ℝ (D.cut.Half → ZMod p)) :
    -g*‖v‖^2 ≤ ⟪v,cutOp D hne v⟫_ℝ := by
  let W := invariantSubmodule D (p:=p)
  obtain ⟨y,hy,z,hz,rfl⟩ := W.exists_add_mem_mem_orthogonal v
  have h0 := (Submodule.mem_orthogonal W z).mp hz
  have hyz : ⟪y,z⟫_ℝ=0 := h0 y hy
  have hT : ⟪cutOp D hne y,z⟫_ℝ=0 := h0 _ (cut_invariant D hne y hy)
  have hc : ⟪cutOne D hne,z⟫_ℝ=0 := h0 _ (one_invariant D hne)
  have hzy : ⟪z,cutOp D hne y⟫_ℝ=0 := (real_inner_comm _ _).trans hT
  have hyz' : ⟪y,cutOp D hne z⟫_ℝ=0 := ((cutOp_isSymmetric D hne y z).symm).trans hT
  have hn : ‖y+z‖^2=‖y‖^2+‖z‖^2 := by
    simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero y z hyz
  rw [hn,map_add,inner_add_left,
    inner_add_right,inner_add_right,hyz',hzy,zero_add,add_zero,mul_add]
  exact add_le_add (invariant y hy) (centered z hc)

end Sarkozy.RecordInduction.UpperPrime.Layer
