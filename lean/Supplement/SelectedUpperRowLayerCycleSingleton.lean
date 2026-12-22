module

public import Supplement.SelectedUpperRowLayerCycleLaw
public import Supplement.SelectedUpperRowPathFrame

/-! The Paley singleton matrix of a rotation cycle acts on three
disjointly supported input functions. Its coefficient is at most √2,
using the two neighbours of each coordinate. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.LayerCycles
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.JointRows Sarkozy.JointRows.StarOps
open Sarkozy.JointRows.PaleyGauss
open ReservedFold (unitLaw)
variable {p : ℕ} [Fact p.Prime]

abbrev D (i j : Fin 3) : ℝ := (sign i j:ℝ)
noncomputable abbrev energy (v : Fin 3→ZMod p→ℝ) := √(∑ i,nrm (unitLaw p) (v i)^2)

private theorem matrix : ∀ i j : Fin 3, sign i j=(![![0,1,-1],![-1,0,1],![1,-1,0]] : Fin 3→Fin 3→ℤ) i j := by decide

private theorem energy_mix (v : Fin 3→ZMod p→ℝ)
    (disj : ∀i j,i≠j → ∀t,v i t*v j t=0) :
    (∑i,nrm (unitLaw p) (fun t=>∑j,D i j*v j t)^2)=2*(∑j,nrm (unitLaw p) (v j)^2) := by
  simp only [nrm_sq_eq_ip,ip,←expect_finset_sum,←FiniteLaw.expect_const_mul]
  apply FiniteLaw.expect_congr;intro t
  simp only [Fin.sum_univ_three,D,matrix]
  norm_num
  nlinarith only [disj 0 1 (by decide) t,disj 1 2 (by decide) t,disj 0 2 (by decide) t]

private theorem row_linear (i : Fin 3) (u : ZMod p→ℝ) (v : Fin 3→ZMod p→ℝ) :
    (∑j,D i j*ip (unitLaw p) u (paley p (v j)))=ip (unitLaw p) u (paley p (fun t=>∑j,D i j*v j t)) := by
  simp only [ip,←FiniteLaw.expect_const_mul,←expect_finset_sum]
  apply FiniteLaw.expect_congr;intro t
  unfold paley
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl;intro a _
  apply sum_congr rfl;intro j _;ring

theorem singleton (h3 : p%4=3) (u v : Fin 3→ZMod p→ℝ)
    (disj : ∀i j,i≠j → ∀t,v i t*v j t=0) :
    |∑i,∑j,D i j*ip (unitLaw p) (u i) (paley p (v j))|≤(3/2)*energy u*energy v := by
  simp_rw [row_linear]
  let w (i : Fin 3) := fun t=>∑j,D i j*v j t
  have hh (i) : |ip (unitLaw p) (u i) (paley p (w i))|≤nrm (unitLaw p) (u i)*nrm (unitLaw p) (w i) :=
    (abs_ip_le _ _ _).trans (mul_le_mul_of_nonneg_left (nrm_paley_le_odd (by omega : p≠2) _) (FiveType.nrm_nonneg _ _))
  apply (abs_sum_le_sum_abs ..).trans
  apply (sum_le_sum (fun i _=>hh i)).trans
  apply (Real.sum_mul_le_sqrt_mul_sqrt univ (fun i=>nrm (unitLaw p) (u i)) (fun i=>nrm (unitLaw p) (w i))).trans
  have eq : ∑i,nrm (unitLaw p) (w i)^2=2*∑j,nrm (unitLaw p) (v j)^2 := energy_mix v disj
  rw [eq,Real.sqrt_mul (by norm_num : (0:ℝ)≤2)]
  have a : √(2:ℝ)≤3/2 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right a (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)).trans_eq (by dsimp only [energy];ring)

theorem ustar_zero (ν : Fin 3→FiniteLaw (ZMod p)) (κ : ℝ) (f : T p→ℝ) (i : Fin 3) (a : ZMod p)
    (h : (ν i).weight a=0) : featU ν κ f i a=0 := by
  unfold featU uStar FiniteLaw.expect
  rw [sum_eq_zero, mul_zero]
  intro x _
  by_cases q : x i=a
  · have z : (blockLaw ν).weight x=0 := by
      change (∏k,(ν k).weight (x k))=0
      exact prod_eq_zero (mem_univ i) (q ▸ h)
    rw [z,zero_mul]
  · simp [q]

end Sarkozy.RecordInduction.UpperPrime.JointRows.LayerCycles
