module

public import Supplement.SelectedUpperRowLayerCycleRetained
public import Supplement.SelectedUpperRowLayerCycleTransfer

/-! Reduce the reserved layer-field matching row to the correlation of a
single three-site rotation orbit. The cross-orbit correction fits all
310 printed matching prices. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows
open Finset Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.Labellings Sarkozy.BlockRows Sarkozy.UpperRecords
  Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.FiveType.TwoCoord Sarkozy.BlockInputs Sarkozy.Peyre

namespace LayerCycles
variable {p : ℕ} [Fact p.Prime]

def ThreeSite (p : ℕ) [Fact p.Prime] :=
  ∀ (b : Y p),Function.Injective (fun i : Fin 2×Fin 3=>b i.1 i.2) →
    ∀ (t : Fin 2) (h : (fibre b t).Nonempty),CorrLe (partLaw b t h) Prod.fst Prod.snd ((35/4)*(√(p:ℝ))⁻¹)

private theorem rate {r : ℝ} (hr : 0≤r) (hsmall : r≤1/10000000) :
    ((35/4)*r+(540*r^2/(1-540*r^2))^2+540*r^2)/(1-540*r^2)≤(8751/1000)*r := by
  have hr2 := pow_le_pow_left₀ hr hsmall 2
  have sup : 99999/100000≤1-540*r^2 := by linarith
  have hd : 0<1-540*r^2 := by linarith
  have q : 540*r^2/(1-540*r^2)≤541*r^2 := by
    rw [div_le_iff₀ hd]; nlinarith only [mul_le_mul_of_nonneg_right sup (sq_nonneg r),sq_nonneg r]
  have s := pow_le_pow_left₀ (div_nonneg (by positivity) hd.le) q 2
  rw [div_le_iff₀ hd]
  nlinarith only [s,mul_le_mul_of_nonneg_right hsmall hr,mul_le_mul_of_nonneg_right hr2 (sq_nonneg r),
    mul_le_mul_of_nonneg_right hsmall (sq_nonneg r),hr]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem prices : ∀ k : Fin 310,(8751/1000:ℚ) ≤ min (((entry k).prices false .L).cE) ((bandRes k .L).h) := by decide +kernel

theorem physical_matching (k : Fin 310) (lo : (bandOf k).1≤p) (h3 : p%4=3) (W : WeilBound (ZMod p))
    (H : ThreeSite p) (n : TailNonempty p) (b : X p) (hb : (nuOf (E n)).weight b≠0) :
    FormBound (nubOf (E n) b) (matchCov (kernelOf (E n) (E n) b))
      (min (((entry k).prices false .L).cE:ℝ) ((bandRes k .L).h:ℝ)*(√(p:ℝ))⁻¹) := by
  let r := (√(p:ℝ))⁻¹
  have hp := (RowFoldE.band_prices k).1.trans lo
  have hr : 0≤r := by dsimp only [r];positivity
  have hq := (Rat.cast_le (K:=ℝ)).mpr (prices k)
  push_cast at hq
  apply Blocks.FormBound.mono (matching_of_corr n b hb (show 0≤(8751/1000)*r by positivity) ?_) (mul_le_mul_of_nonneg_right hq hr)
  intro z hz μ v h f g hf hg
  have H' := corr_of_parts hp h3 W z hz μ v h (show 0≤(35/4)*r by positivity) (H z hz) f g hf hg
  have e : 540/(p:ℝ)=540*r^2 := by dsimp only [r];rw [inv_pow,Real.sq_sqrt (Nat.cast_nonneg _),div_eq_mul_inv]
  simp only [e] at H'
  exact H'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (rate hr (RowFoldE.inv_sqrt_le hp))
    (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))

end LayerCycles
end Sarkozy.RecordInduction.UpperPrime.JointRows
