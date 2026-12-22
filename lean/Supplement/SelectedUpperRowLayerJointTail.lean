module

public import Supplement.SelectedUpperRowLayerJointFeatures

/-! The explicit transport/error price fits every printed one-layer L joint
price once p reaches 10^24. Only the signed feature inequality enters. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Joint
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.Labellings
  Sarkozy.JointRows Sarkozy.UpperRecords
open LayerCycles (Y)
variable {p : ℕ} [Fact p.Prime]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem printed_floor : ∀ k : Fin 310,(15501255/1000000:ℚ)≤((entry k).prices false .L).joint := by decide +kernel

omit [Fact p.Prime] in
theorem tail_price (hp : 10^24≤p) :
    physicalPrice p (1550124/100000+11523*(√(p:ℝ))⁻¹) ≤ 15501255/1000000*(√(p:ℝ))⁻¹ := by
  let r := (√(p:ℝ))⁻¹
  let J0 := 1-61/(p:ℝ)
  let L := 1-1500*r
  have high : (10:ℝ)^24≤p := by exact_mod_cast hp
  have pp : (0:ℝ)<p := by linarith
  have sr : 1000000000000≤√(p:ℝ) := (Real.le_sqrt (by norm_num) pp.le).mpr (by norm_num at high ⊢;exact high)
  have hr : 0≤r := by positivity
  have hs : r≤1/1000000000000 := by
    dsimp only [r];rw [←one_div];exact one_div_le_one_div_of_le (by norm_num) sr
  have j0 : 99999999999999999999/100000000000000000000≤J0 := by
    have h : 61/(p:ℝ) ≤ 1/100000000000000000000 := by
      rw [div_le_iff₀ pp]
      linarith
    dsimp only [J0];linarith
  have jp : 0<J0 := by linarith only [j0]
  have lp : 0<L := by dsimp only [L];linarith only [hs]
  have small : (1550124/100000+11523*r)/J0≤15501240012/1000000000 := by
    rw [div_le_iff₀ jp]
    linarith only [j0,hs]
  have c : (1550124/100000+11523*r)/J0+13365000*r≤155012534/10000000 := by linarith only [small,hs]
  have t := mul_le_mul c (show 1+3005*r≤1+3005/1000000000000 by linarith only [hs])
    (show 0≤1+3005*r by positivity) (by norm_num)
  have goal : (((1550124/100000+11523*r)/J0+13365000*r)*(1+3005*r))/L≤15501255/1000000 := by
    rw [div_le_iff₀ lp]
    dsimp only [L]
    linarith only [t,hs]
  have bound := mul_le_mul_of_nonneg_right goal hr
  change (((1550124/100000+11523*r)*r/J0+13365000*r^2)*(1+3005*r))/L ≤ (15501255/1000000)*r
  convert bound using 1
  ring

theorem selected_of_features_above (k : Fin 310) (lo : (bandOf k).1≤p) (hp : 10^24≤p)
    (h3 : p%4=3) (W : WeilBound (ZMod p)) (n : TailNonempty p)
    (features : ∀ b : Y p,∀ hb : Function.Injective (unc b),
      FeatureLower ((RowFoldE.band_prices k).1.trans lo) h3 W b hb (1550124/100000)) :
    MiddleRange.JointEstimate p (LayerCycles.E n) (F n) ((entry k).prices false .L) := by
  apply selected_of_product k lo h3 W n (a:=1550124/100000+11523*(√(p:ℝ))⁻¹) (by positivity)
    (fun b hb=>product_of_features _ h3 W b hb (features b hb))
  apply (tail_price hp).trans
  have h := Rat.cast_le (K:=ℝ) |>.mpr (printed_floor k)
  push_cast at h
  exact mul_le_mul_of_nonneg_right h (by positivity)

end Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Joint
