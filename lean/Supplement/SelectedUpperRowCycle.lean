module

public import Supplement.SelectedUpperRowChecks
public import Sarkozy.JointRows.StarTailBound
public import Sarkozy.JointRows.StarJointRows
public import Sarkozy.JointRows.StarBridge
public import Sarkozy.JointRows.PinnedRemainder

/-! The unrestricted six-edge star of the reserved matching-field row. -/
@[expose] public section

open scoped BigOperators

namespace Sarkozy.RecordInduction.UpperPrime.JointRows.RowFoldE

open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.JointRows Sarkozy.JointRows.StarOps
  Sarkozy.ExtractionK Sarkozy.PartV Sarkozy.UpperRecords

def sign (i j : Fin 3) : ℤ := if i = j then 0 else 1

theorem signs (i j : Fin 3) : sign i j = 0 ∨ sign i j = 1 ∨ sign i j = -1 := by
  simp [sign]; split <;> simp_all

variable {p : ℕ} [Fact p.Prime]

abbrev noPins (p : ℕ) (_ : Fin 3) (_ : ZMod p) : ℤ := 0
abbrev triples (M : Finset (ZMod p)) := pinLab M (noPins p)

@[simp] theorem pin_count (i : Fin 3) : pinCount (noPins p) i = 0 := by
  simp [pinCount, pinRoots, noPins]

def rho : ℚ := 24142135623731/10000000000000

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem band_prices : ∀ k : Fin 310, (10^14:ℕ) ≤ (bandOf k).1 ∧
    rho ≤ ((entry k).prices false .E).cF ∧
    (88:ℚ)^2 ≤ (((entry k).prices false .E).cF-rho)^2*((bandOf k).1:ℚ) := by decide +kernel

theorem two_star : Star.eStar 2 1 ≤ (rho:ℝ) := by
  rw [Star.eStar]
  norm_num [rho]
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 8 by norm_num)
  nlinarith [Real.sqrt_nonneg (8:ℝ)]

omit [Fact p.Prime] in
theorem inv_sqrt_le (hp : 10^14 ≤ p) : (√(p:ℝ))⁻¹ ≤ 1/10000000 := by
  have hr : (10000000:ℝ) ≤ √(p:ℝ) :=
    (Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)).mpr (by norm_num; exact_mod_cast hp)
  rw [one_div]
  exact inv_anti₀ (by norm_num) hr

theorem price (k : Fin 310) (hp : (bandOf k).1 ≤ p) :
    (rho:ℝ)*(√(p:ℝ))⁻¹+88*(√(p:ℝ))⁻¹^2 ≤
      (((entry k).prices false .E).cF:ℝ)*(√(p:ℝ))⁻¹ := by
  obtain ⟨h0,h1,h2⟩ := band_prices k
  have h1' : (rho:ℝ) ≤ (((entry k).prices false .E).cF:ℝ) := by exact_mod_cast h1
  have h2' := (Rat.cast_le (K := ℝ)).mpr h2
  push_cast at h2'
  have hp' : ((bandOf k).1:ℝ) ≤ p := by exact_mod_cast hp
  have hs : (88:ℝ)^2 ≤ (((((entry k).prices false .E).cF:ℝ)-rho)*√(p:ℝ))^2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    exact h2'.trans (mul_le_mul_of_nonneg_left hp' (sq_nonneg _))
  have hlo := (sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 88)
    (mul_nonneg (sub_nonneg.mpr h1') (Real.sqrt_nonneg _))).mp hs
  have hpos : 0 < √(p:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (Fact.out : p.Prime).pos)
  field_simp
  linarith

private theorem abs_sign (i j : Fin 3) : |(sign i j:ℝ)| = (sign i j:ℝ) := by
  simp only [sign]; split <;> norm_num

private theorem schur : Influence.OpBound univ univ (fun i j => |(sign i j:ℝ)|) 2 := by
  have h (i : Fin 3) : (∑ j, (sign i j:ℝ)) ≤ 2 := by
    fin_cases i <;> norm_num [sign, Fin.sum_univ_succ]
  have h' (j : Fin 3) : (∑ i, (sign i j:ℝ)) ≤ 2 := by
    fin_cases j <;> norm_num [sign, Fin.sum_univ_succ]
  simpa [abs_sign] using Influence.opBound_schur (A := fun i j => |(sign i j:ℝ)|)
    (fun _ _ => abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (0:ℝ) ≤ 2)
    (fun i _ => by simpa only [abs_sign] using h i)
    (fun j _ => by simpa only [abs_sign] using h' j)

private theorem grams : ∀ i : Fin 3, ∑ i', ∑ T ∈ sets2 (Fin 3),
    (∏ j ∈ T, sign i j)*(∏ j ∈ T, sign i' j) ≤ 1 := by decide +kernel

theorem unrestricted (h3 : p%4=3) :
    let ν := fun _ : Fin 3 => FiniteLaw.uniform (ZMod p)
    PerpBound (blockLaw ν) (Coll.starKer sign) ((rho:ℝ)*(√(p:ℝ))⁻¹) := by
  intro ν f g hf hg
  let D : Fin 3 → Fin 3 → ℝ := fun i j => (sign i j:ℝ)
  have hg' (i : Fin 3) : (∑ i', ∑ T ∈ sets2 (Fin 3), (∏ j ∈ T, D i j)*(∏ j ∈ T, D i' j)) ≤ 1 := by
    dsimp only [D]
    exact_mod_cast grams i
  have hD (i j : Fin 3) : |D i j| ≤ 1 := by simp only [D,sign]; split <;> norm_num
  have hA (i : Fin 3) : ∑ i', ∑ T ∈ sets2 (Fin 3),
      |rowParityCoef (p:=p) D i T| * |rowParityCoef (p:=p) D i' T| ≤ 1 := by
    simpa only [rowParityCoef, abs_mul, abs_pow, PaleyGauss.chiR, PaleyGauss.chi_neg_one h3,
      Int.cast_neg, Int.cast_one, abs_neg, abs_one, one_pow, one_mul, Finset.abs_prod, D,abs_sign] using hg' i
  have hsym (i j : Fin 3) : D j i = D i j := by simp only [D,sign,eq_comm]
  have hB (i : Fin 3) : ∑ i', ∑ T ∈ sets2 (Fin 3),
      |coefB D i T| * |coefB D i' T| ≤ 1 := by
    simpa only [coefB, Finset.abs_prod, D,abs_sign, hsym] using hg' i
  have h := starKernel_bound_odd (by omega : p≠2) ν D (sets2 (Fin 3))
    (κ:=1) (β:=0) (d:=2) (G:=1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hD (fun _ _ => by simp [ν,FiniteLaw.uniform,one_div])
    (fun _ _ t _ => by simp [ν,mchi,FiniteLaw.expect,FiniteLaw.uniform,← Finset.mul_sum,
      PaleyGauss.sum_chiR_sub h3]) (fun _ h => mem_sets2.mp h) schur hA hB f g hf hg
  simp only [one_mul,Real.sqrt_one,mul_zero,add_zero] at h
  rw [show (Coll.starKer sign : (Fin 3 → ZMod p) → _ → ℝ) = starKernel D (sets2 (Fin 3)) from
    funext fun x => funext fun y => starKer_eq_starKernel h3 sign signs x y, kf_eq_bform]
  apply h.trans
  rw [mul_comm (√(p:ℝ))⁻¹]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right two_star (by positivity)) (FiveType.nrm_nonneg _ _))
    (FiveType.nrm_nonneg _ _)

end Sarkozy.RecordInduction.UpperPrime.JointRows.RowFoldE
