module

public import Supplement.SelectedUpperRowReservedFoldPairs
public import Supplement.PhysicalUpperLineEdgePaley

/-! Maximal correlation of the unpinned strict Paley edge with its diagonal removed. -/
@[expose] public section
open scoped BigOperators
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.ReservedFold
open Finset Sarkozy.Peyre Sarkozy.JointRows Sarkozy.NormBoundsPaper
open Sarkozy.RecordInduction.UpperRepair.LineEdge
variable {p : ℕ} [Fact p.Prime]

noncomputable abbrev unitLaw (p : ℕ) [Fact p.Prime] := FiniteLaw.uniform (ZMod p)

theorem id_uniform : UniformAt (unitLaw p) id := fun _=>rfl
noncomputable abbrev wholeEdge (h3 : p%4=3) := law (unitLaw p) id id id_uniform (by omega)

theorem whole_weight (h3 : p%4=3) (x y : ZMod p) :
    (wholeEdge h3).weight (x,y)=if edge x y then 2/((p:ℝ)*((p:ℝ)-1)) else 0 := by
  have hp : (p:ℝ)≠0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  change ((unitLaw p).weight x)*((unitLaw p).weight y*((p:ℝ)*kP p (y-x)))=_
  simp only [unitLaw,FiniteLaw.uniform,ZMod.card,kP,edge]
  by_cases he : quadraticChar (ZMod p) (y-x)=1 <;> simp only [he,ite_true,ite_false,mul_zero]
  field_simp

theorem whole_left (h3 : p%4=3) (x : ZMod p) : (Thin.left (wholeEdge h3)).weight x=(p:ℝ)⁻¹ := by
  have h := sum_row (unitLaw p) id id id_uniform (by omega : p≠2) x
  rw [Thin.left_weight]
  exact h.trans (by simp [unitLaw,FiniteLaw.uniform,ZMod.card])
theorem whole_right (h3 : p%4=3) (x : ZMod p) : (Thin.right (wholeEdge h3)).weight x=(p:ℝ)⁻¹ := by
  have h := sum_col (unitLaw p) id id id_uniform (by omega : p≠2) x
  rw [Thin.right_weight]
  exact h.trans (by simp [unitLaw,FiniteLaw.uniform,ZMod.card])

theorem whole_corr (h3 : p%4=3) : CorrLe (wholeEdge h3) Prod.fst Prod.snd (rho p) := by
  have lm : Thin.left (wholeEdge h3)=unitLaw p := Peyre.law_ext fun x=>by simp [whole_left,unitLaw,FiniteLaw.uniform,ZMod.card]
  have rm : Thin.right (wholeEdge h3)=unitLaw p := Peyre.law_ext fun x=>by simp [whole_right,unitLaw,FiniteLaw.uniform,ZMod.card]
  intro f g _ hg
  have hg0 : (unitLaw p).expect g=0 := by rw [←rm,Thin.right_expect]; exact hg
  have hcomp (v : ZMod p→ℝ) : component (unitLaw p) id v = v := by
    funext x
    rw [component,FiniteLaw.expect_uniform,ZMod.card]
    simp only [id_eq,Finset.sum_ite_eq',mem_univ,ite_true]
    field_simp [Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero]
  have h := ordered (unitLaw p) id id id_uniform h3 f g hg0
  rw [hcomp,hcomp] at h
  rw [←Thin.left_expect (wholeEdge h3) (fun x=>f x^2),←Thin.right_expect (wholeEdge h3) (fun y=>g y^2),lm,rm]
  simpa only [Recentering.nrm,Recentering.ip,sq,mul_assoc] using h

end Sarkozy.RecordInduction.UpperPrime.JointRows.ReservedFold
