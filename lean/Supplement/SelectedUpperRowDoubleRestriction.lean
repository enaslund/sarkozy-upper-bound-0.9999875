module

public import Supplement.SelectedUpperRowDoubleStar
public import Sarkozy.JointRows.Restrict

/-! Restriction of the ordinary star to six distinct labels outside the middle tuple. -/
@[expose] public section

open scoped BigOperators
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.DoubleE

open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.JointRows
  Sarkozy.ExtractionK Sarkozy.Labellings Sarkozy.Peyre

variable {p : ℕ} [Fact p.Prime]

theorem restricted (hp : 10^14 ≤ p) (h3 : p%4=3) 
    (M : Finset (ZMod p)) (hM : M.card ≤ 6) (μ : FiniteLaw (Fin 6 → ZMod p))
    (hμ : ∀ x, μ.weight x = if x ∈ tuples M then ((tuples M).card:ℝ)⁻¹ else 0) :
    PerpBound μ (Coll.starKer sign) ((rho:ℝ)*(√(p:ℝ))⁻¹+(√(p:ℝ))⁻¹^2) := by
  let r := (√(p:ℝ))⁻¹
  let I := fun x => x∈tuples M
  have hpI := iid_pos hp M hM
  have hlow := iid_lower M hM
  rw [reference M μ hμ hpI]
  intro f g hf hg
  have hr0 : 0 ≤ r := by dsimp only [r]; positivity
  have hr : r ≤ 1/10000000 := RowFoldE.inv_sqrt_le hp
  have hr2 := pow_le_pow_left₀ hr0 hr 2
  have hprice : (rho:ℝ)*r/prob (iid p) I ≤ (rho:ℝ)*r+r^2 := by
    rw [div_le_iff₀ hpI]
    have hρ : (rho:ℝ) ≤ 8 := by norm_num [rho]
    have hρ0 : (0:ℝ) ≤ rho := by norm_num [rho]
    have hsmall : 51*((rho:ℝ)*r+r^2) ≤ 1 := by
      linarith [mul_le_mul_of_nonneg_right hρ hr0]
    have h1 := mul_le_mul_of_nonneg_left hlow (add_nonneg (mul_nonneg hρ0 hr0) (sq_nonneg r))
    change (rho:ℝ)*r ≤ ((rho:ℝ)*r+r^2)*prob (iid p) I
    nlinarith only [h1,mul_le_mul_of_nonneg_right hsmall (sq_nonneg r)]
  have h := Cuts.restriction_centred (iid p) (iid p) I I hpI hpI
    (Coll.starKer sign) (c:=(rho:ℝ)*r) (fun u v hu hv => by
      rw [← Restrict.kf_eq_kernelForm]
      exact unrestricted h3 u v hu hv) f g hf hg
  rw [Real.sqrt_mul_self hpI.le,← Restrict.kf_eq_kernelForm] at h
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hprice
    (FiveType.nrm_nonneg _ _)) (FiveType.nrm_nonneg _ _))

end Sarkozy.RecordInduction.UpperPrime.JointRows.DoubleE
