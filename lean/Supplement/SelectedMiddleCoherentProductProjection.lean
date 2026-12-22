module

public import Supplement.SelectedMiddleCoherentRawStars
public import Sarkozy.PositiveRoots.CoherentZPhysical
public import Sarkozy.PositiveRoots.CoherentZGram
public import Sarkozy.PositiveRoots.CoherentZException

/-! Conditional means and the two-coordinate centered projection on auxiliary
fields. Taking the mean on the literal diagonal of the double projection
subtracts precisely the full mean. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent.Expansion
open Sarkozy.Cuts Sarkozy.Recentering
variable {X Y : Type*} [Fintype X] [Fintype Y]

noncomputable def meanRight (β : FiniteLaw Y) (F : X×Y→ℝ) (x : X) := β.expect (fun y => F (x,y))
noncomputable def meanLeft (α : FiniteLaw X) (F : X×Y→ℝ) (y : Y) := α.expect (fun x => F (x,y))
noncomputable def centerRight (β : FiniteLaw Y) (F : X×Y→ℝ) (a : X×Y) := F a-meanRight β F a.1
noncomputable def centerLeft (α : FiniteLaw X) (F : X×Y→ℝ) (a : X×Y) := F a-meanLeft α F a.2
noncomputable def both (α : FiniteLaw X) (β : FiniteLaw Y) (F : X×Y→ℝ) := centerLeft α (centerRight β F)

theorem meanLeft_norm (α : FiniteLaw X) (β : FiniteLaw Y) (F : X×Y→ℝ) : nrm β (meanLeft α F)≤nrm (α.product β) F := by
  apply le_of_sq_le_sq _ (nrm_nonneg _ _); rw [nrm_sq_expect,nrm_sq_expect,FiniteLaw.expect_product,expect_comm]
  exact β.expect_mono (fun y => α.mean_sq_le_second_moment (fun x => F (x,y)))

theorem centerRight_norm (α : FiniteLaw X) (β : FiniteLaw Y) (F : X×Y→ℝ) : nrm (α.product β) (centerRight β F)≤nrm (α.product β) F := by
  apply le_of_sq_le_sq _ (nrm_nonneg _ _); simp only [nrm_sq_expect,FiniteLaw.expect_product]
  apply α.expect_mono; intro x
  have e := pow_le_pow_left₀ (nrm_nonneg _ _) (nrm_center_le β (fun y => F (x,y))) 2
  simpa only [nrm_sq_expect,centerRight,meanRight,center] using e

theorem centerLeft_norm (α : FiniteLaw X) (β : FiniteLaw Y) (F : X×Y→ℝ) : nrm (α.product β) (centerLeft α F)≤nrm (α.product β) F := by
  apply le_of_sq_le_sq _ (nrm_nonneg _ _); simp only [nrm_sq_expect,FiniteLaw.expect_product]
  rw [expect_comm α β,expect_comm α β]
  apply β.expect_mono; intro y
  have e := pow_le_pow_left₀ (nrm_nonneg _ _) (nrm_center_le α (fun x => F (x,y))) 2
  simpa only [nrm_sq_expect,centerLeft,meanLeft,center] using e

theorem both_norm (α : FiniteLaw X) (β : FiniteLaw Y) (F : X×Y→ℝ) : nrm (α.product β) (both α β F)≤nrm (α.product β) F :=
  (centerLeft_norm α β _).trans (centerRight_norm α β F)

theorem both_col (α : FiniteLaw X) (β : FiniteLaw Y) (F : X×Y→ℝ) (y : Y) : α.expect (fun x => both α β F (x,y))=0 :=
  expect_center α (fun x => centerRight β F (x,y))

theorem both_row (α : FiniteLaw X) (β : FiniteLaw Y) (F : X×Y→ℝ) (x : X) : β.expect (fun y => both α β F (x,y))=0 := by
  simp only [both,centerLeft,meanLeft,FiniteLaw.expect_sub]
  rw [expect_comm β α]
  have row (u : X) : β.expect (fun y => centerRight β F (u,y))=0 := expect_center β (fun y => F (u,y))
  simp only [row,FiniteLaw.expect_const,sub_self]

omit [Fintype Y] in
theorem diagonal_both (π : FiniteLaw X) (F : X×X→ℝ) :
    π.expect (fun x => both π π F (x,x)) = π.expect (fun x => F (x,x))-(π.product π).expect F := by
  simp only [both,centerLeft,centerRight,meanLeft,meanRight,FiniteLaw.expect_sub,FiniteLaw.expect_const,FiniteLaw.expect_product]
  rw [expect_comm π π (fun y x => F (x,y))]
  ring

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent.Expansion
