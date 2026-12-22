module
public import Supplement.PhysicalUpperLineDenseLowArmAverage
import all Supplement.PhysicalUpperLineDenseLowArmTrace

/-! A first-moment certificate for each complete physical star, including
the degree-two terms at their exact 1/p scale. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low.Arms
open Finset Sarkozy.SpectralC Sarkozy.SpectralD Sarkozy.SpectralD.StarMatrix
open Sarkozy.Labellings Sarkozy.PartV Sarkozy.Cuts
variable {p : ℕ} [Fact p.Prime] {s : Bool}

def massCost (D : Insertion.Coeff) : ℚ := ∑ j,∑ S∈sets D j,|coeff D j S|

private theorem arm_bound (D : Insertion.Coeff) (hp : p≠2) (w : WeilBound (ZMod p))
    (x : I→ZMod p) (hx : Function.Injective x) :
    |arm D x|≤(cost D:ℝ)*rp p+(massCost D:ℝ)*(p:ℝ)⁻¹ := by
  rw [sparse]
  calc _ ≤ ∑ j,∑ S∈sets D j, |(coeff D j S:ℝ)| *((dfee S:ℝ)*rp p+(p:ℝ)⁻¹) := by
         apply (abs_sum_le_sum_abs ..).trans
         apply sum_le_sum
         intro j _
         apply (abs_sum_le_sum_abs ..).trans
         apply sum_le_sum
         intro S hs
         rw [abs_mul]
         apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
         have hS:= (mem_filter.mp hs).2
         have z:=abs_starMean_le_aConst hp w (card_pos.mp (by omega):S.Nonempty) x hx.injOn
         have na : ¬S.card≤1 := by omega
         rw [aConst,ite_eq_right na] at z
         by_cases e : S.card=2
         · simpa only [e,ite_true,dfee,Nat.cast_zero,zero_mul,zero_add] using z
         · have c : ((S.card-1:ℕ):ℝ)=(S.card:ℝ)-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
           simp only [dfee,e,ite_false,c] at z ⊢
           linarith only [z,inv_nonneg.mpr (Nat.cast_nonneg p : (0:ℝ)≤p)]
       _ = _ := by
         simp only [cost,massCost,Rat.cast_sum,Rat.cast_mul,Rat.cast_natCast,Rat.cast_abs,mul_add,←mul_assoc,sum_add_distrib,sum_mul]

private theorem expect_arm (hn : (injLabellings (ZMod p) (G s)).Nonempty) (D : Insertion.Coeff)
    (hp : p≠2) (w : WeilBound (ZMod p)) :
    |(halfLaw hn).expect (arm D)|≤(cost D:ℝ)*rp p+(massCost D:ℝ)*(p:ℝ)⁻¹ := by
  let μ:=halfLaw hn
  apply (μ.abs_expect_le _).trans
  rw [←μ.expect_const ((cost D:ℝ)*rp p+(massCost D:ℝ)*(p:ℝ)⁻¹)]
  unfold FiniteLaw.expect
  apply sum_le_sum
  intro x _
  by_cases feasible : x∈injLabellings (ZMod p) (halfGraph s)
  · have inj : Function.Injective x :=
      fun i j eq=>((mem_injLabellings_iff_feasible _ _).mp feasible).1 i (mem_univ _) j (mem_univ _) eq
    exact mul_le_mul_of_nonneg_left (arm_bound D hp w x inj) (μ.nonneg _)
  · simp only [show μ.weight x=0 from ite_eq_right feasible,zero_mul,le_refl]

theorem mean_bound (hn : (injLabellings (ZMod p) (G s)).Nonempty) (h3 : p%4=3)
    (w : WeilBound (ZMod p)) (D : Insertion.Coeff) :
    let μ:=halfLaw hn
    |High.form μ (High.star D) (fun _=>1) (fun _=>1)|≤
      ((cost D+cost (transpose D):ℚ):ℝ)*rp p+((massCost D+massCost (transpose D):ℚ):ℝ)*(p:ℝ)⁻¹ := by
  dsimp only
  rw [average hn D h3]
  exact (abs_add_le ..).trans ((add_le_add (expect_arm hn D (by omega) w) (expect_arm hn _ (by omega) w)).trans_eq
    (by push_cast; ring))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem physical_RL : cost (component 2 0)+cost (transpose (component 2 0))≤361 ∧
    massCost (component 2 0)+massCost (transpose (component 2 0))≤350 := by decide +kernel

theorem rl_mean (hn : (injLabellings (ZMod p) (G s)).Nonempty) (h3 : p%4=3)
    (w : WeilBound (ZMod p)) (a : Fin 4) :
    |High.form (halfLaw hn) (High.star (component 2 a)) (fun _=>1) (fun _=>1)|≤361*rp p+350*(p:ℝ)⁻¹ := by
  have e : component 2 a=component 2 0 := by funext i j; rfl
  rw [e]
  exact (mean_bound hn h3 w (component 2 0)).trans (add_le_add
    (mul_le_mul_of_nonneg_right (by exact_mod_cast physical_RL.1) (by unfold rp; positivity))
    (mul_le_mul_of_nonneg_right (by exact_mod_cast physical_RL.2) (by positivity)))

end Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low.Arms
