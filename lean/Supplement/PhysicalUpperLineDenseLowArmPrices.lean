module
public import Supplement.PhysicalUpperLineDenseLowArmTrace

/-! The complete physical RL arm has a one-centred price of 187 times the
Weil radius in either orientation. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low.Arms
open Finset Sarkozy.SpectralC Sarkozy.SpectralD Sarkozy.Labellings Sarkozy.PartV Sarkozy.Recentering Sarkozy.Cuts
variable {p : ℕ} [Fact p.Prime] {s : Bool}
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

private theorem cost_RL : cost (component 2 0)≤187 ∧ cost (transpose (component 2 0))≤187 := by decide +kernel

theorem swap (D : Insertion.Coeff) (h3 : p%4=3) (μ : FiniteLaw (I→ZMod p)) (f g : (I→ZMod p)→ℝ) :
    High.form μ (High.star D) f g=High.form μ (High.star (transpose D)) g f := by
  unfold High.form
  rw [Cuts.expect_comm μ μ]
  apply μ.expect_congr
  intro y
  apply μ.expect_congr
  intro x
  rw [flip h3]
  ring

theorem rl_arm (hn : (injLabellings (ZMod p) (G s)).Nonempty) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (a : Fin 4) (f : (I→ZMod p)→ℝ) (hf : (halfLaw hn).expect f=0) (rev : Bool) :
    let μ:=halfLaw hn
    let K:=High.star (p:=p) (component 2 a)
    |if rev then High.form μ K (fun _=>1) f else High.form μ K f (fun _=>1)|≤187*rp p*nrm μ f := by
  have pos : 0≤rp p := by unfold rp; positivity
  have equal : component 2 a=component 2 0 := by funext i j; rfl
  dsimp only
  rw [equal]
  cases rev
  · simp only [Bool.false_eq_true,ite_false]
    exact (one_side hn _ (by omega) w f hf).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast cost_RL.1) pos) (nrm_nonneg ..))
  · simp only [ite_true]
    rw [swap _ h3]
    exact (one_side hn _ (by omega) w f hf).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast cost_RL.2) pos) (nrm_nonneg ..))

end Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low.Arms
