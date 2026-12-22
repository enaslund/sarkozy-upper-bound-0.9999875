module

public import Supplement.SelectedUpperRowLayerJointReservedTail

/-! Transporting the 14.505 leading price fits all 310 printed rows from the first band endpoint. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Joint
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.Labellings
  Sarkozy.JointRows Sarkozy.UpperRecords
open LayerCycles (Y)
variable {p : ℕ} [Fact p.Prime]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem band_first : ∀ k : Fin 310,183618441838592≤(bandOf k).1 := by decide +kernel

omit [Fact p.Prime] in
theorem low_price (hp : 183618441838592≤p) :
    physicalPrice p (14505/1000+11523*(√(p:ℝ))⁻¹) ≤ 15501255/1000000*(√(p:ℝ))⁻¹ := by
  let r := (√(p:ℝ))⁻¹
  let J0 := 1-61/(p:ℝ)
  let L := 1-1500*r
  have high : (183618441838592:ℝ)≤p := by exact_mod_cast hp
  have pp : (0:ℝ)<p := by linarith
  have sr : 13549000≤√(p:ℝ) := (Real.le_sqrt (by norm_num) pp.le).mpr (by norm_num at high ⊢;linarith only [high])
  have hr : 0≤r := by positivity
  have hs : r≤1/13549000 := by
    dsimp only [r];rw [←one_div];exact one_div_le_one_div_of_le (by norm_num) sr
  have j0 : 99999999999/100000000000≤J0 := by
    have h : 61/(p:ℝ) ≤ 1/100000000000 := by
      rw [div_le_iff₀ pp]
      linarith
    dsimp only [J0];linarith
  have jp : 0<J0 := by linarith only [j0]
  have lp : 0<L := by dsimp only [L];linarith only [hs]
  have small : (14505/1000+11523*r)/J0≤1450586/100000 := by
    rw [div_le_iff₀ jp]
    linarith only [j0,hs]
  have c : (14505/1000+11523*r)/J0+13365000*r≤15493/1000 := by linarith only [small,hs]
  have t := mul_le_mul c (show 1+3005*r≤1+3005/13549000 by linarith only [hs])
    (show 0≤1+3005*r by positivity) (by norm_num)
  have goal : (((14505/1000+11523*r)/J0+13365000*r)*(1+3005*r))/L≤15501255/1000000 := by
    rw [div_le_iff₀ lp]
    dsimp only [L]
    linarith only [t,hs]
  have bound := mul_le_mul_of_nonneg_right goal hr
  change (((14505/1000+11523*r)*r/J0+13365000*r^2)*(1+3005*r))/L ≤ (15501255/1000000)*r
  convert bound using 1
  ring

end Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Joint
