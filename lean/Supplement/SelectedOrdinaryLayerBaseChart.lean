module

public import Supplement.SelectedOrdinaryLayerBaseChange
public import Supplement.SelectedUpperRowOrdinaryLayerChart

@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Base
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.Labellings Sarkozy.ExtractionK
  Sarkozy.JointRows Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.UpperRecords
variable {p : ℕ} [Fact p.Prime]

variable (hp : 10^14≤p) (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b)

theorem first_moments_matrix (s : Bool) :
    let μ := law hp W hb
    let K := Coll.rawKer (F:=ZMod p) (matrix s)
    let d := 100000*(√(p:ℝ))⁻¹
    |RowsA.mass μ K-1|≤d ∧ nrm μ (cen μ (kone μ K))≤d ∧ nrm μ (cen μ (kone' μ K))≤d := by
  intro μ K d
  have sg := signs s
  have good (x : Flat p) (hx : μ.weight x≠0) : x∈S b := by by_contra e;exact hx (ite_eq_right e)
  have L : nrm μ (fun x=>kone μ K x-1)≤d := nrm_le_of_abs_le _ _ (by positivity) (fun x hx=>point hp W hb (good x hx) s)
  have R : nrm μ (fun x=>kone' μ K x-1)≤d := nrm_le_of_abs_le _ _ (by positivity) (fun x hx=>by
    have eq : kone' μ K x = kone μ (Coll.rawKer (pinSwap (matrix s))) x :=
      sum_congr rfl fun y _=>congrArg (μ.weight y * ·) (raw_swap_matrix s y x).symm
    rw [eq]
    exact point_of_degrees hp W hb (good x hx) (pinSwap (matrix s)) (pinSwap_signs sg)
      (by intro j;rw [degreeSwap];cases s <;> decide) (by cases s <;> decide +kernel))
  have center (f : Flat p→ℝ) : nrm μ (cen μ f) ≤ nrm μ (fun x=>f x-1) := by
    have eq : cen μ f=cen μ (fun x=>f x-1) := by funext x; simp only [cen,FiniteLaw.expect_sub,FiniteLaw.expect_const]; ring
    rw [eq]; exact RowsA.nrm_cen_le _ _
  refine ⟨?_,(center _).trans L,(center _).trans R⟩
  rw [RowsA.mass,kf_one_one,←μ.expect_const 1,←FiniteLaw.expect_sub]
  exact (Cuts.abs_expect_le_nrm μ _).trans L

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Base
