module

public import Supplement.SelectedUpperRootHistoricalDegreeModel
public import Supplement.SelectedUpperRootHistoricalDegreePhysical
public import Supplement.SelectedUpperRootHistoricalDegreeSymmetry
public import Supplement.SelectedUpperRootHistoricalDegreeData

/-! Trace control of the full one-frequency physical Gram. The three allowances
only need a scalar mean square of one-coordinate completion errors. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.RootFrame.DegreeBounds
open Finset HistoricalGrid Sarkozy.SpectralC Sarkozy.SpectralD Sarkozy.SpectralD.Cx Sarkozy.Labellings

variable {p : ℕ} [Fact p.Prime]

noncomputable def correction (hne : (injLabellings (ZMod p) (physical .layer).G).Nonempty)
    (j : Site .layer) (x : Site .layer→ZMod p) (a : ZMod p) : ℝ :=
  DegreeGram.column (physical .layer) hne j x a-DegreeModel.model .layer j x a

def variancePrice : I → ℚ | .s53 => 450 | .s54 => 160 | .s55 => 68
private def balance : I → ℚ | .s53 => 1/2 | .s54 => 1/3 | .s55 => 1/5

set_option maxRecDepth 20000 in
private theorem compare_price (i : I) : 0<balance i ∧ 0≤variancePrice i ∧
    (1+balance i)*(1+(MidpointFrame.feature .layer:ℚ)*q i)*(MidpointFrame.raw .layer)^2+
        (1+(balance i)⁻¹)*(100001/100000)*variancePrice i ≤ budget i := by cases i <;> decide +kernel

private theorem young {t : ℝ} (ht : 0<t) (a b : ℂ) :
    ‖a+b‖^2 ≤ (1+t)*‖a‖^2+(1+t⁻¹)*‖b‖^2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  apply h.trans
  apply (mul_le_mul_iff_of_pos_right ht).mp
  have hi : t⁻¹*t=1 := inv_mul_cancel₀ ht.ne'
  nlinarith only [sq_nonneg (t*‖a‖-‖b‖),congrArg (·*‖b‖^2) hi]

private theorem mode_sum {J Y : Type*} [Fintype J] (K K' : J→Y→ZMod p→ℝ) (w : J→ℂ) (x : Y) :
    DegreeTrace.mode (fun j y a=>K j y a+K' j y a) w x = DegreeTrace.mode K w x+DegreeTrace.mode K' w x := by
  simp only [DegreeTrace.mode,kerMap,Complex.ofReal_add,add_mul,sum_add_distrib,mul_add]

theorem one_test (i : I) (hp : HistoricalGrid.floor (stage i)≤p) (hp3 : p%4=3) (W : Target.Weil)
    (hne : (injLabellings (ZMod p) (physical .layer).G).Nonempty)
    (hv : DegreeTrace.trace ((physical .layer).halfLaw hne).weight (correction hne) ≤ (variancePrice i:ℝ)) :
    DegreeGram.OneTest (physical .layer) hne (budget i:ℝ) := by
  intro w
  let D := physical .layer
  let μ := (D.halfLaw hne).weight
  let modK := DegreeModel.model .layer (p:=p)
  let diff := correction hne
  have h52 := (floor52 (stage i)).trans hp
  have hp2 : p≠2 := by omega
  have hw := weilBound_of_target W p hp2
  have hM := DegreeModel.bound .layer (by omega : 2^46≤p) hp3 hw hne w
  have hD := DegreeTrace.bound hp3 μ (D.halfLaw hne).nonneg (labAction μ (halfLaw_hyps D hne).2.2.1) diff
    (fun j s b hs hs' x a=>congrArg₂ (·-·) (DegreeGram.column_cov _ hne j s b hs hs' x a) (DegreeModel.cov .layer j s b hs hs' x a)) w
  have ht := (Rat.cast_pos (K:=ℝ)).mpr (compare_price i).1
  let t : ℝ := balance i
  have ht' : 0<t := ht
  have e : ∀ x,DegreeTrace.mode (DegreeGram.column D hne) w x=DegreeTrace.mode modK w x+DegreeTrace.mode diff w x := by
    have he : DegreeGram.column D hne=fun j x a=>modK j x a+diff j x a := by funext j x a; unfold diff correction modK; ring
    intro x; rw [he]; exact mode_sum _ _ w x
  rw [DegreeGram.physical_mode _ hne hp2]
  change ∑ x, μ x*‖DegreeTrace.mode (DegreeGram.column D hne) w x‖^2 ≤ _
  have htotal : ∑ x,μ x*‖DegreeTrace.mode (DegreeGram.column D hne) w x‖^2 ≤
      (1+t)*∑ x,μ x*‖DegreeTrace.mode modK w x‖^2+(1+t⁻¹)*∑ x,μ x*‖DegreeTrace.mode diff w x‖^2 := by
    rw [mul_sum,mul_sum,←sum_add_distrib]
    apply sum_le_sum
    intro x _
    rw [e]
    exact (mul_le_mul_of_nonneg_left (young ht' _ _) ((D.halfLaw hne).nonneg x)).trans_eq (by ring)
  have hrat : (p:ℝ)/((p:ℝ)-1)≤100001/100000 := by
    have h : (2:ℝ)^52≤p := by exact_mod_cast h52
    exact (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hp0 : 0<(p:ℝ) := by positivity
  have hr : 0≤rp p := by unfold rp; positivity
  have hd : 0<(p:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have hpress : 1/((p:ℝ)-1) ≤ (100001/100000)*(rp p)^2 := by
    rw [rp_sq]
    calc _ = ((p:ℝ)/((p:ℝ)-1))*(p:ℝ)⁻¹ := by field_simp
         _ ≤ _ := mul_le_mul_of_nonneg_right hrat (inv_nonneg.mpr hp0.le)
  have hV := (Rat.cast_nonneg (K:=ℝ)).mpr (compare_price i).2.1
  have hP := (Rat.cast_le (K:=ℝ)).mpr (compare_price i).2.2
  push_cast at hP
  change (1+t)*(1+(MidpointFrame.feature .layer:ℝ)*(q i:ℝ))*(MidpointFrame.raw .layer:ℝ)^2+
    (1+t⁻¹)*(100001/100000)*(variancePrice i:ℝ)≤(budget i:ℝ) at hP
  have hrow : DegreeTrace.trace μ diff/((p:ℝ)-1) ≤ (variancePrice i:ℝ)*((100001/100000)*(rp p)^2) := by
    rw [div_eq_mul_one_div]; exact mul_le_mul hv hpress (one_div_nonneg.mpr hd.le) hV
  have hDO := hD.trans (mul_le_mul_of_nonneg_right hrow (Spectral.sqn_nonneg w))
  have hMO := hM.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (add_le_add_right
    (mul_le_mul_of_nonneg_left (rate i hp) (Nat.cast_nonneg (MidpointFrame.feature .layer))) 1) (sq_nonneg _)) (Spectral.sqn_nonneg w))
  apply htotal.trans
  apply (add_le_add (mul_le_mul_of_nonneg_left hMO (by positivity : 0≤1+t))
    (mul_le_mul_of_nonneg_left hDO (by positivity : 0≤1+t⁻¹))).trans
  nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hP (sq_nonneg (rp p))) (Spectral.sqn_nonneg w)]

end Sarkozy.RecordInduction.UpperPrime.RootFrame.DegreeBounds
