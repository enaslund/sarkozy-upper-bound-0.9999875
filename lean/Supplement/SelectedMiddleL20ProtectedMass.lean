module

public import Supplement.SelectedMiddleL20CoreBlockParameters

/-! Positive mass on the physical core throughout the selected prime range. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Protected.Features
open Sarkozy.L20Cap Sarkozy.Labellings Sarkozy.Cuts Sarkozy.Recentering

variable {p : ℕ} [Fact p.Prime]

noncomputable def aMinus (p : ℕ) := (1-eta p)*(1-eta p-16*(p:ℝ)⁻¹)

omit [Fact p.Prime] in
private theorem lower_factor (hp : 1024≤p) : 0<1-eta p-16*(p:ℝ)⁻¹ := by
  have hd : (1024:ℝ)≤p := by exact_mod_cast hp
  have hx : (32:ℝ)≤Real.sqrt p := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by norm_num; exact hp)
  have hq : (p:ℝ)⁻¹≤(1024:ℝ)⁻¹ := inv_anti₀ (by norm_num) hd
  have hr : (Real.sqrt p)⁻¹≤(32:ℝ)⁻¹ := inv_anti₀ (by norm_num) hx
  unfold eta; rw [div_eq_mul_inv,div_eq_mul_inv]; linarith

omit [Fact p.Prime] in
theorem aMinus_pos (hp : 1024≤p) : 0<aMinus p := by
  have h := lower_factor hp
  have hq : 0≤(p:ℝ)⁻¹ := by positivity
  exact mul_pos (by linarith) h

theorem mass_lower [Nonempty (PairT (ZMod p))] (h3 : p%4=3) (hp : 1024≤p) (w : Target.Weil) (C : CoreT (ZMod p)) :
    aMinus p≤rmass C := by
  let q := (p:ℝ)⁻¹
  let κ := Kbar C.val
  have hq : 0≤q := by dsimp [q]; positivity
  have hd : 0<1-q := sub_pos.mpr (PositiveRoots.CoherentFrame.prime_q_lt_one (p:=p))
  have hdev : |κ-1|≤eta p := by
    simpa only [κ,ZMod.card,eta] using Kbar_dev (F:=ZMod p) (by rw [ZMod.ringChar_zmod_n]; omega) (weilBound_of_target w p (by omega)) C.property.1
  have hk : 1-eta p≤κ := by linarith only [(abs_le.mp hdev).1]
  have ht : 0<1-eta p-16*q := lower_factor hp
  have hL : 0≤1-eta p := by linarith
  have H := mul_le_mul hk (sub_le_sub_right hk (16*q)) ht.le (hL.trans hk)
  rw [rmass_eq (JointRows.PaleyGauss.chi_neg_one h3),ZMod.card,le_div_iff₀ hd]
  change aMinus p*(1-q)≤κ^2-16*q*κ
  have ha : 0≤aMinus p := (aMinus_pos hp).le
  calc
    _ ≤ aMinus p := (mul_le_mul_of_nonneg_left (sub_le_self 1 hq) ha).trans_eq (mul_one _)
    _ ≤ _ := H.trans_eq (by ring)

theorem aNorm_lower [Nonempty (PairT (ZMod p))] [Nonempty (CoreT (ZMod p))]
    (h3 : p%4=3) (hp : 1024≤p) (w : Target.Weil) : aMinus p≤aNorm p := by
  have H := abs_ip_le (coreLaw (F:=ZMod p)) rmass (fun _ => 1)
  simp only [ip,mul_one,nrm_one] at H
  exact (coreLaw.const_le_expect (mass_lower h3 hp w)).trans ((le_abs_self _).trans H)

end Sarkozy.RecordInduction.MiddleRoot.L20.Protected.Features
