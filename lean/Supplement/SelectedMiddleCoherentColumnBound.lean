module

public import Supplement.SelectedMiddleCoherentColumnCharacter

/-! A signed dictionary multiplier bound. Grouping right characters and
using the certified sum of squared left coefficients brings the multiplier
price from 39/15 down to 2, including on coincident labels. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent.Expansion.CharacterColumns
open Finset Sarkozy.Cuts Sarkozy.Recentering Sarkozy.PositiveRoots Sarkozy.L20Cap
open Sarkozy.SpectralC.TwoLabel Sarkozy.PartV.CoherentDictionary Sarkozy.PositiveRoots.CoherentFrame

private theorem sum_sq {X I : Type*} [Fintype X] (μ : FiniteLaw X) (l : List I) (a : I→X→ℝ)
    {s : ℝ} (hs : ∀ x, (l.map (fun i => (a i x)^2)).sum ≤ s) (f : X→ℝ) :
    (l.map (fun i => nrm μ (fun x => a i x*f x)^2)).sum ≤ s*nrm μ f^2 := by
  simp only [nrm_sq_expect,mul_pow]
  rw [←expect_list,←FiniteLaw.expect_const_mul]
  apply μ.expect_mono; intro x
  rw [List.sum_map_mul_right]
  exact mul_le_mul_of_nonneg_right (hs x) (sq_nonneg _)

variable {p : ℕ} [Fact p.Prime]
theorem score_bound_two (μ : FiniteLaw (Full p)) (K : Full p→Full p→ℝ) {c : ℝ} (hc : 0≤c)
    (hK : ∀ f g, |kernelForm μ μ K f g| ≤ c*nrm μ f*nrm μ g) (f : Full p→ℝ) :
    |kernelForm μ μ (scoreTerm K) f f| ≤ (2*Real.sqrt p*c)*nrm μ f^2 := by
  let π := fieldLaw p
  let F := fun b z x => coefficient b x z*f x
  let G := fun (b : HalfSupport × List (HalfSupport × ℤ)) z x => phase b.1 x z*f x
  let φ := fun b z => kernelForm μ μ K (F b z) (G b z)
  have e : scoreTerm K=fun x y => (Real.sqrt p/15)*(columns.map (fun b => K x y*ip π (coefficient b x) (phase b.1 y))).sum := by
    funext x y; rw [scoreTerm,column_score,List.sum_map_mul_left]; ring
  rw [e,kernelForm_smul,kernelForm_list,abs_mul,abs_of_nonneg (show 0≤Real.sqrt p/15 by positivity)]
  have em (b : HalfSupport × List (HalfSupport × ℤ)) :
      kernelForm μ μ (fun x y => K x y*ip π (coefficient b x) (phase b.1 y)) f f=π.expect (φ b) :=
    modulation_form μ π K (coefficient b) (phase b.1) f f
  simp_rw [em]
  rw [←expect_list]
  have point (z : ZMod p) : |(columns.map fun b => φ b z).sum|≤30*c*nrm μ f^2 := by
    have h (b : HalfSupport × List (HalfSupport × ℤ)) : |φ b z| ≤ c*(nrm μ (F b z)^2/4+nrm μ (G b z)^2) := by
      apply (hK _ _).trans
      rw [mul_assoc]; apply mul_le_mul_of_nonneg_left _ hc
      nlinarith only [sq_nonneg (nrm μ (F b z)/2-nrm μ (G b z))]
    apply (abs_map_sum columns (fun b => φ b z)).trans
    apply (List.sum_le_sum (g:=fun b => c*(nrm μ (F b z)^2/4+nrm μ (G b z)^2)) (fun b _ => h b)).trans
    rw [List.sum_map_mul_left,List.sum_map_add]
    simp only [div_eq_mul_inv,List.sum_map_mul_right]
    have A := sum_sq μ columns (fun b x => coefficient b x z) (left_sq · z) f
    have B := sum_sq μ columns (fun b x => phase b.1 x z) (right_sq · z) f
    change (columns.map (fun b => nrm μ (F b z)^2)).sum ≤ 59*nrm μ f^2 at A
    change (columns.map (fun b => nrm μ (G b z)^2)).sum ≤ 15*nrm μ f^2 at B
    calc _ ≤ c*(30*nrm μ f^2) := mul_le_mul_of_nonneg_left (by linarith only [A,B,sq_nonneg (nrm μ f)]) hc
         _ = _ := by ring
  have v := (π.abs_expect_le _).trans (π.expect_le_const point)
  apply (mul_le_mul_of_nonneg_left v (show 0≤Real.sqrt p/15 by positivity)).trans_eq
  ring

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent.Expansion.CharacterColumns
