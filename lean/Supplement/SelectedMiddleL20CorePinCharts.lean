module

public import Supplement.SelectedMiddleL20CorePinNonstars
public import Sarkozy.PositiveRoots.CoherentDiagonalMaps
public import Sarkozy.L20Cap.CoreCount
public import Mathlib.Data.Fin.Tuple.Basic

/-! The remaining three labels of the paper's admissible core after
pinning coordinate i to t. The exact comparison with the three-label
cube retains the factor 16/θ. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Protected.CorePin
open Finset Sarkozy.Cuts Sarkozy.Recentering Sarkozy.SpectralC.TwoLabel Sarkozy.L20Cap

variable {p : ℕ} [Fact p.Prime]
private theorem cube_sum {n : ℕ} (f : (Fin n→ZMod p)→ℝ) :
    (cube p (Fin n)).expect f=(∑ x,f x)/(p:ℝ)^n := by
  unfold FiniteLaw.expect cube Sarkozy.FiveType.Blocks.blockLaw fieldLaw FiniteLaw.uniform
  simp only [ZMod.card,prod_const,card_univ,Fintype.card_fin,←mul_sum]
  rw [inv_pow]; ring

/-- Fubini with the pinned label fixed, in the actual tuple order. -/
theorem cube_at (i : Fin 4) (t : ZMod p) (f : (Fin 3→ZMod p)→ℝ) :
    (cube p (Fin 4)).expect (fun C => if C i=t then f (i.removeNth C) else 0)=
      (p:ℝ)⁻¹*(cube p (Fin 3)).expect f := by
  rw [cube_sum,cube_sum]
  have hsum : (∑ C : Fin 4→ZMod p, if C i=t then f (i.removeNth C) else 0)=∑ z,f z := by
    rw [←(Fin.insertNthEquiv (fun _ : Fin 4 => ZMod p) i).sum_comp]
    simp only [Fin.insertNthEquiv_apply,Fin.insertNth_apply_same,Fintype.sum_prod_type]
    rw [sum_comm]; simp
    apply sum_congr rfl; intro x _
    change f (i.removeNth (i.insertNth (α:=fun _ : Fin 4 => ZMod p) t x))=f x
    rw [Fin.removeNth_insertNth]
  rw [hsum]
  have h : (p:ℝ)≠0 := by exact_mod_cast (Fact.out (p:=p.Prime)).ne_zero
  field_simp

variable [Nonempty (CoreT (ZMod p))]

theorem pin_mass (h3 : p%4=3) (i : Fin 4) (t : ZMod p) :
    L20Cap.prob coreLaw (fun C : CoreT (ZMod p) => C.val i=t)=(p:ℝ)⁻¹ := by
  let h := fun s : ZMod p => if t=s then (1:ℝ) else 0
  have H := PositiveRoots.CoherentFrame.core_coordinate_square h3 i h
  have he (s : ZMod p) : h s^2=(if s=t then (1:ℝ) else 0) := by by_cases hs : t=s <;> simp [h,hs,eq_comm]
  unfold L20Cap.prob
  simp_rw [he] at H
  rw [H]
  change (FiniteLaw.uniform (ZMod p)).expect _=_
  rw [FiniteLaw.expect_uniform,sum_ite_eq',ZMod.card]
  simp

theorem pin_pos (h3 : p%4=3) (i : Fin 4) (t : ZMod p) : 0<L20Cap.prob coreLaw (fun C : CoreT (ZMod p) => C.val i=t) := by
  rw [pin_mass h3]
  exact inv_pos.mpr (Nat.cast_pos.mpr (Fact.out (p:=p.Prime)).pos)

noncomputable def pinned (h3 : p%4=3) (i : Fin 4) (t : ZMod p) :=
  L20Cap.condLaw coreLaw (fun C : CoreT (ZMod p) => C.val i=t) (pin_pos h3 i t)

/-- The density of the three unpinned core labels is at most 16/θ, with
no loss in p from fixing the other coordinate. -/
theorem pinned_comparison (h3 : p%4=3) (h7 : 7<p) (i : Fin 4) (t : ZMod p)
    (f : (Fin 3→ZMod p)→ℝ) (hf : ∀ x,0≤f x) :
    (pinned h3 i t).expect (fun C => f (i.removeNth C.val))≤coreCubeDensity p*(cube p (Fin 3)).expect f := by
  let φ := fun C : Fin 4→ZMod p => if C i=t then f (i.removeNth C) else 0
  have hφ (C : Fin 4→ZMod p) : 0≤φ C := by dsimp [φ]; split_ifs <;> first | exact hf _ | exact le_rfl
  have H := coreLaw_cube_comparison h3 h7 φ hφ
  rw [show (cube p (Fin 4)).expect φ=_ from cube_at i t f] at H
  have hp : (p:ℝ)≠0 := by exact_mod_cast (Fact.out (p:=p.Prime)).ne_zero
  rw [pinned,L20Cap.condLaw_expect,pin_mass h3,inv_inv]
  have e (C : CoreT (ZMod p)) : (if C.val i=t then (1:ℝ) else 0)*f (i.removeNth C.val)=φ C.val := by
    dsimp [φ]; split_ifs <;> ring
  rw [FiniteLaw.expect_congr _ e]
  exact (mul_le_mul_of_nonneg_left H (Nat.cast_nonneg p)).trans_eq (by field_simp)

end Sarkozy.RecordInduction.MiddleRoot.L20.Protected.CorePin
