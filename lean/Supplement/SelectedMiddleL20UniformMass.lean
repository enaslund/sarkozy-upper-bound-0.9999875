module

public import Supplement.SelectedMiddleL20RectangleMassFloor
public import Supplement.SelectedMiddleL20UniformPolynomials

/-! Deterministic majorants for the physical core moment, the rectangle mass,
and the norm of the softened row mass throughout the selected range. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Protected.Features.Schur.Uniform
open Sarkozy.Labellings Sarkozy.L20Cap Sarkozy.Cuts Sarkozy.Recentering Sarkozy.SpectralC
open Sarkozy.PositiveRoots.CoherentFrame Sarkozy.Variance
open PrivatePin (fullLaw)

structure PrimeRange (p : ℕ) (r : ℝ) : Prop where
  threshold : 2^24≤p
  root : (Real.sqrt p)⁻¹=r
  square : (p:ℝ)⁻¹=r^2
  radius : Range r

theorem primeRange {p : ℕ} (hp : 2^24≤p) : PrimeRange p ((Real.sqrt p)⁻¹) := by
  have hR : (4096:ℝ)≤Real.sqrt p := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by norm_num; exact hp)
  exact ⟨hp,rfl,by rw [inv_pow,Real.sq_sqrt (Nat.cast_nonneg p)],⟨by positivity [hR],by
    rw [one_div]; exact inv_anti₀ (by norm_num) hR⟩⟩

variable {p : ℕ} {r : ℝ} (d : PrimeRange p r)
include d

theorem PrimeRange.sq_small : r^2≤1/4096^2 :=
  (pow_le_pow_left₀ d.radius.pos.le d.radius.small 2).trans_eq (by norm_num)

theorem PrimeRange.eta_formula : Features.eta p = 2*r^2+11*r := by
  unfold Features.eta
  rw [div_eq_mul_inv,div_eq_mul_inv,d.root,d.square]

theorem PrimeRange.z4_pos : 0<RootMarginal.Z4 (r^2) := by
  have h := d.sq_small
  unfold RootMarginal.Z4
  exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)

theorem PrimeRange.star : starMeanPrice p ≤ 3*r^3 := by
  unfold starMeanPrice
  dsimp only
  rw [d.root,d.square,div_le_iff₀ d.z4_pos]
  unfold RootMarginal.Z4
  convert star_polynomial d.radius using 1
  ring

theorem PrimeRange.dA : Features.dA p ≤ 5*r := by
  have hr : 0≤r := d.radius.pos.le
  have hs := d.radius.small
  have hD : 0<1-r^2 := by linarith only [d.sq_small]
  have hdK : dKappa p≤(9/4)*r := by
    unfold dKappa rp
    rw [d.root,d.square]
    apply (le_sub_iff_add_le).mp
    apply Real.sqrt_le_iff.mpr
    refine ⟨by nlinarith only [mul_nonneg hr (show 0≤9/4-2*r by linarith)],?_⟩
    rw [div_le_iff₀ d.z4_pos]
    unfold RootMarginal.Z4
    convert variance_polynomial d.radius using 1
    ring
  unfold Features.dA
  rw [d.eta_formula,d.square,div_le_iff₀ hD]
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left hdK (by positivity : 0≤2+(2*r^2+11*r)+16*r^2)) le_rfl)
  exact dA_polynomial d.radius

variable [Fact p.Prime] [Nonempty (CoreT (ZMod p))]

theorem PrimeRange.mean (h3 : p%4=3) (ao : Target.AhlgrenOno) : meanPlus p≤3*r^2 := by
  have hX := d.threshold
  have hb := meanPlus_le h3 (by omega) ao
  rw [d.square] at hb
  have h : 3*r^3≤r^2 := by
    nlinarith only [mul_nonneg (sq_nonneg r) (show 0≤1-3*r by linarith only [d.radius.small])]
  linarith only [hb,d.star,h]

theorem PrimeRange.z (h3 : p%4=3) (ao : Target.AhlgrenOno) : zSquared p≤1001/1000 := by
  have hh := (le_max_right 0 _).trans (d.mean h3 ao)
  have B := zSquared_le_of_mean h3 hh
  rw [d.square] at B
  exact B.trans ((div_le_iff₀ (by linarith only [d.sq_small] : 0<1-r^2)).mpr (z_polynomial d.radius))

variable [Nonempty (PairT (ZMod p))]

theorem PrimeRange.a (h3 : p%4=3) (w : Target.Weil) (ao : Target.AhlgrenOno) : aNorm p ≤ 1+380*r^2 := by
  have hD : 0<1-r^2 := by linarith only [d.sq_small]
  have hX := d.threshold
  have hη (C : CoreT (ZMod p)) : |Kbar C.val-1| ≤ eta p := by
    simpa only [ZMod.card,eta] using Kbar_dev (by rw [ZMod.ringChar_zmod_n]; omega)
      (weilBound_of_target w p (by omega)) C.property.1
  have B := rmass_norm_le (JointRows.PaleyGauss.chi_neg_one h3) hη
    ((le_max_right 0 _).trans (d.mean h3 ao))
  rw [ZMod.card,d.square,d.eta_formula] at B
  apply le_trans B
  rw [div_le_iff₀ hD]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  convert mass_norm_polynomial d.radius using 1 <;> ring

theorem PrimeRange.mass (h3 : p%4=3) (ao : Target.AhlgrenOno) : 1-17*r^2≤rectangleMass p := by
  have hX := d.threshold
  have h : starMeanPrice p≤(p:ℝ)⁻¹/2 := by
    rw [d.square]
    apply d.star.trans
    nlinarith only [mul_nonneg (sq_nonneg r) (show 0≤1/2-3*r by linarith only [d.radius.small])]
  simpa only [d.square] using rectangleMass_lower h3 (by omega) ao h

end Sarkozy.RecordInduction.MiddleRoot.L20.Protected.Features.Schur.Uniform
