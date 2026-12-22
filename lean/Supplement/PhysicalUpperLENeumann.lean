module

public import Sarkozy.UpperComparison.DenseLaws
public import Sarkozy.F7Repair.OneWay
public import Sarkozy.Structured.RepairNeumann

/-! The split Neumann repair on the supports of a raw pair law, including
zero-weight points. Its target is the same old half law on each side. -/

@[expose] public section

namespace Sarkozy.RecordInduction.UpperRepair.LE
open Finset Sarkozy.F7Repair Sarkozy.Structured Sarkozy.Recentering Sarkozy.UpperComparison

variable {X : Type*} [Fintype X]

/-- The analytic hypotheses of the split Neumann estimate on the actual
supports. The two target deficits are determined by the old half law. -/
structure NeumannData (ν : FiniteLaw (X × X)) (m : FiniteLaw X) where
  left : Submodule ℝ (SX ν → ℝ)
  right : Submodule ℝ (SY ν → ℝ)
  left_centered : ∀ f ∈ left, (resX ν).expect f = 0
  right_centered : ∀ g ∈ right, (resY ν).expect g = 0
  map_left : ∀ g ∈ right, condA ν g ∈ left
  map_right : ∀ f ∈ left, condB ν f ∈ right
  target_left : tu ν m ∈ left
  target_right : tv ν m ∈ right
  U : ℝ
  K : ℝ
  ρ : ℝ
  e : ℝ
  N : ℕ
  N_pos : 1 ≤ N
  K_nonneg : 0 ≤ K
  ρ_nonneg : 0 ≤ ρ
  ρ_lt : ρ < 1
  density_left : ∀ x, |m.weight x - mX ν x| ≤ U * mX ν x
  density_right : ∀ z, |m.weight z - mY ν z| ≤ U * mY ν z
  contract : ∀ g ∈ right, nrm (resX ν) (condA ν g) ≤ ρ * nrm (resY ν) g
  conditional_left : ∀ (g : SY ν → ℝ) x, |condA ν g x| ≤ K * nrm (resY ν) g
  conditional_right : ∀ (f : SX ν → ℝ) z, |condB ν f z| ≤ K * nrm (resX ν) f
  residual_left : nrm (resX ν) (tu ν m - condA ν (tv ν m)) ≤ e
  residual_right : nrm (resY ν) (tv ν m - condB ν (tu ν m)) ≤ e
  gate : 2 * denseFN N U K ρ e < 1

variable {ν : FiniteLaw (X × X)} {m : FiniteLaw X} (D : NeumannData ν m)

private theorem abs_density_ratio {a b U : ℝ} (hb : 0 < b) (h : |a - b| ≤ U*b) :
    |a/b-1| ≤ U := by
  rw [show a/b-1=(a-b)/b by field_simp,abs_div,abs_of_pos hb,div_le_iff₀ hb]
  exact h

/-- Solving the linear system on its supported subspaces gives two bounded
functions on the full chart and *both* old-marginal equations. -/
theorem NeumannData.exists_repair_in_spaces : ∃ f g : X → ℝ,
    (fun x : SX ν => f x.val) ∈ D.left ∧ (fun z : SY ν => g z.val) ∈ D.right ∧
    (∀ x, |f x| ≤ denseFN D.N D.U D.K D.ρ D.e) ∧ (∀ z, |g z| ≤ denseFN D.N D.U D.K D.ρ D.e) ∧
    (∀ x, ∑ z, ν.weight (x,z) * (1 + f x + g z) = m.weight x) ∧
    (∀ z, ∑ x, ν.weight (x,z) * (1 + f x + g z) = m.weight z) := by
  obtain ⟨f,fin,g,gin,_,_,hf,hg,_,_,hcap⟩ := repair_neumann (resP ν) (resX ν) (resY ν)
    (resP_fst ν) (resP_snd ν) (resX_pos ν) (resY_pos ν) (condA ν) (condB ν)
    (resP_condA ν) (resP_condB ν) D.left D.right D.left_centered D.right_centered
    D.map_left D.map_right D.ρ_nonneg D.ρ_lt D.contract D.K_nonneg D.conditional_left D.conditional_right
    (tu ν m) (tv ν m) D.target_left D.target_right
    (fun x => abs_density_ratio (resX_pos ν x) (D.density_left x.1))
    (fun z => abs_density_ratio (resY_pos ν z) (D.density_right z.1)) D.residual_left D.residual_right
  obtain ⟨hF,hG⟩ := hcap D.N D.N_pos
  obtain ⟨x,hx⟩ : ∃ x, mX ν x ≠ 0 := by
    by_contra! hk
    have hs := sum_mX ν
    simp [hk] at hs
  let x₀ : SX ν := ⟨x,hx⟩
  have hC := (abs_nonneg (f x₀)).trans (hF x₀)
  refine ⟨extX ν f,extY ν g,?_,?_,?_,?_,?_,?_⟩
  · simpa only [extX_val] using fin
  · simpa only [extY_val] using gin
  · intro x
    unfold extX
    split_ifs with h
    · exact hF _
    · simpa only [abs_zero,denseFN] using hC
  · intro z
    unfold extY
    split_ifs with h
    · exact hG _
    · simpa only [abs_zero,denseFN] using hC
  · intro x
    by_cases hx : mX ν x = 0
    · simp only [weight_eq_zero_of_mX ν hx,zero_mul,sum_const_zero]
      have hh := D.density_left x
      rw [hx,sub_zero,mul_zero,abs_nonpos_iff] at hh
      exact hh.symm
    · let x' : SX ν := ⟨x,hx⟩
      have he := hf x'
      change f x' + (∑ z : SY ν, ν.weight (x,z.1) * g z) / mX ν x = m.weight x / mX ν x - 1 at he
      field_simp [hx] at he
      rw [← sum_SY ν (fun z => ν.weight (x,z) * (1 + extX ν f x + extY ν g z))
        (fun z hz => by rw [weight_eq_zero_of_mY ν hz,zero_mul])]
      simp only [extY_val,mul_add,mul_one,sum_add_distrib,← sum_mul,sum_SY_weight]
      rw [show extX ν f x = f x' from extX_val ν f x']
      linarith
  · intro z
    by_cases hz : mY ν z = 0
    · simp only [weight_eq_zero_of_mY ν hz,zero_mul,sum_const_zero]
      have hh := D.density_right z
      rw [hz,sub_zero,mul_zero,abs_nonpos_iff] at hh
      exact hh.symm
    · let z' : SY ν := ⟨z,hz⟩
      have he := hg z'
      change g z' + (∑ x : SX ν, ν.weight (x.1,z) * f x) / mY ν z = m.weight z / mY ν z - 1 at he
      field_simp [hz] at he
      rw [← sum_SX ν (fun x => ν.weight (x,z) * (1 + extX ν f x + extY ν g z))
        (fun x hx => by rw [weight_eq_zero_of_mX ν hx,zero_mul])]
      simp only [extX_val,mul_add,mul_one,sum_add_distrib,← sum_mul,sum_SX_weight]
      rw [show extY ν g z = g z' from extY_val ν g z']
      linarith

/-- Solving the linear system on its supported subspaces gives two bounded
functions on the full chart and *both* old-marginal equations. -/
theorem NeumannData.exists_repair : ∃ f g : X → ℝ,
    (∀ x, |f x| ≤ denseFN D.N D.U D.K D.ρ D.e) ∧ (∀ z, |g z| ≤ denseFN D.N D.U D.K D.ρ D.e) ∧
    (∀ x, ∑ z, ν.weight (x,z) * (1 + f x + g z) = m.weight x) ∧
    (∀ z, ∑ x, ν.weight (x,z) * (1 + f x + g z) = m.weight z) := by
  obtain ⟨f,g,_,_,bounds⟩ := D.exists_repair_in_spaces
  exact ⟨f,g,bounds⟩

end Sarkozy.RecordInduction.UpperRepair.LE
