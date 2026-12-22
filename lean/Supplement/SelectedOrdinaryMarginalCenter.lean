module

public import Supplement.SelectedOrdinaryMarginalRow
public import Supplement.SelectedOrdinaryMarginalOrdered

public import Supplement.SelectedOrdinaryMarginalPrime

/-! Centering contracts the honest strict reference norm. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Marginal
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.JointRows Sarkozy.Labellings Sarkozy.UpperRecords Sarkozy.PartV Sarkozy.PartVLaws
variable {p : ℕ} [Fact p.Prime]

theorem raw_norm (hp : floor≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (hW : Target.Weil)
    (hM : Target.MovingRoot) {b : Flat p} (hb : Function.Injective b) :
    let μ := Base.law (floor_low hp) W hb
    nrm μ (fun x=>kone μ (Coll.rawKer (matrix true)) x-kone μ (Coll.rawKer (matrix false)) x) ≤
      (163448/1000)*(√(p:ℝ))⁻¹ := by
  intro μ
  let D := fun x=>kone μ (Coll.rawKer (matrix true)) x-kone μ (Coll.rawKer (matrix false)) x
  let F := fun x=>∑i,strand b x i
  let err := fun x=>D x-F x
  let r := (√(p:ℝ))⁻¹
  have r0 : 0≤r := by positivity
  have r1 : r≤1/10^12 := floor_rate hp
  have rr : r^2=(p:ℝ)⁻¹ := by rw [inv_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  have main : nrm μ F≤(163445/1000)*r := ordered hp h3 W hW hM hb
  have rest : nrm μ err≤(3/1000)*r := by
    apply nrm_le_of_abs_le μ err (by positivity)
    intro x hx
    have good : x∈S b := by by_contra e;exact hx (ite_eq_right e)
    have a := row_remainder (floor_low hp) W hb good
    have c := trace_remainder h3 hb good
    change |D x-delta b x|≤25*10^8/(p:ℝ) at a
    change |delta b x-F x|≤410000000/(p:ℝ) at c
    change |D x-F x|≤_
    apply (abs_sub_le (D x) (delta b x) (F x)).trans
    rw [div_eq_mul_inv,←rr] at a c
    nlinarith only [a,c,mul_le_mul_of_nonneg_right r1 r0,r0]
  have eq : D=(fun x=>F x+err x) := funext fun x=>by dsimp only [err];ring
  change nrm μ D≤_
  rw [eq]
  apply (Cuts.nrm_add_le μ F err).trans
  change nrm μ F+nrm μ err≤(163448/1000)*r
  linarith only [main,rest]

theorem center_bound (hp : floor≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (hW : Target.Weil)
    (hM : Target.MovingRoot) {b : Flat p} (hb : Function.Injective b) :
    let μ := Base.law (floor_low hp) W hb
    nrm μ (cen μ (fun x=>kone μ (Coll.rawKer (matrix true)) x-kone μ (Coll.rawKer (matrix false)) x)) ≤
      (163448/1000)*(√(p:ℝ))⁻¹ := by
  intro μ
  exact (RowsA.nrm_cen_le μ _).trans (raw_norm hp h3 W hW hM hb)

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Marginal
