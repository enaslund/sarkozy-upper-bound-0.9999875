module

public import Supplement.SelectedMiddleL20RectangleNormalization

/-! The exact first moment and positivity of the centered square give a lower
bound for the mass of one accepting six-label rectangle. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Protected.Features.Schur
open Sarkozy.L20Cap Sarkozy.Cuts Sarkozy.Recentering Sarkozy.PositiveRoots.CoherentFrame
open PrivatePin (Full fullLaw)

variable {p : ℕ} [Fact p.Prime] [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

theorem mass_numerator (h3 : p%4=3) :
    (1-(p:ℝ)⁻¹)*rectangleMass p =
      coreLaw.expect (fun C : CoreT (ZMod p) => (Kbar C.val-1)^2)+
      (2-16*(p:ℝ)⁻¹)*coreLaw.expect (fun C : CoreT (ZMod p) => Kbar C.val-1)+
        (1-16*(p:ℝ)⁻¹) := by
  have hq := prime_q_lt_one (p:=p)
  rw [rectangleMass_eq,←FiniteLaw.expect_const_mul,←FiniteLaw.expect_const_mul]
  rw [←FiniteLaw.expect_add,←FiniteLaw.expect_const (coreLaw (F:=ZMod p)) (1-16*(p:ℝ)⁻¹),←FiniteLaw.expect_add]
  apply coreLaw.expect_congr
  intro C
  rw [rmass_eq (JointRows.PaleyGauss.chi_neg_one h3),ZMod.card]
  field_simp [sub_ne_zero.mpr hq.ne']
  ring

theorem rectangleMass_lower (h3 : p%4=3) (h7 : 7<p) (ao : Target.AhlgrenOno)
    (hstar : starMeanPrice p ≤ (p:ℝ)⁻¹ / 2) : 1-17*(p:ℝ)⁻¹ ≤ rectangleMass p := by
  have hq := prime_q_lt_one (p:=p)
  have hp8 : (8:ℝ)≤p := by exact_mod_cast h7
  have h8 : (p:ℝ)⁻¹≤8⁻¹ := inv_anti₀ (by norm_num) hp8
  have hs := (abs_le.mp (Kbar_mean_bound h3 h7 ao)).1
  have hm : 0 ≤ coreLaw.expect (fun C : CoreT (ZMod p) => Kbar C.val-1) := by
    have : 0 ≤ (p:ℝ)⁻¹ := by positivity
    linarith only [this,hstar,hs]
  have he := mass_numerator h3
  have hn := coreLaw.second_moment_nonneg (fun C : CoreT (ZMod p) => Kbar C.val-1)
  have hM : 0≤rectangleMass p := (fullLaw p).expect_nonneg fun x => Rk_nonneg_actual h3 x.1 x.2
  have hMq := mul_nonneg (show 0≤(p:ℝ)⁻¹ by positivity) hM
  have h0 : 0≤2-16*(p:ℝ)⁻¹ := by linarith
  nlinarith only [he,hn,hMq,mul_nonneg h0 hm,show 0≤(p:ℝ)⁻¹ by positivity]

end Sarkozy.RecordInduction.MiddleRoot.L20.Protected.Features.Schur
