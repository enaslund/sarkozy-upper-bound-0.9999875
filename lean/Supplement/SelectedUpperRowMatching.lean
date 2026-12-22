module

public import Supplement.SelectedUpperRowDisjoint
public import Supplement.SelectedUpperRowChecks

/-! Applying the conditional sampling bound at all 620 matching-field prices
of the ordinary and reserved upper records. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows

open Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.Labellings Sarkozy.BlockRows Sarkozy.BlockInputs
  Sarkozy.UpperRecords Sarkozy.TailCorr Sarkozy.FiveType Sarkozy.FiveType.TwoCoord Sarkozy.FiveType.Blocks

def samplingPrice (k : Fin 310) (ordinary : Bool) : ℚ :=
  let h := if ordinary then (bandOrd k .E).h else (bandRes k .E).h
  min ((entry k).prices ordinary .E).cE h

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem sampling_prices : ∀ (k : Fin 310) (ordinary : Bool),
    let g := samplingPrice k ordinary
    let d : ℚ := if ordinary then 6 else 3
    400 ≤ (bandOf k).1 ∧ 0 < g ∧ (d+g)^2 ≤ g^2*(bandOf k).1 := by decide +kernel

private theorem sampling_gate {X p d g : ℝ} (hx : 400 ≤ X) (hp : X ≤ p)
    (hd : 0 ≤ d) (hg : 0 < g) (hs : (d+g)^2 ≤ g^2*X) :
    d/(p-20) ≤ g*(√p)⁻¹ := by
  have hp0 : 0 < p := by linarith
  have h20 : 20 ≤ √p := (Real.le_sqrt (by norm_num) hp0.le).mpr (by linarith)
  have hsqrt : 0 < √p := by linarith
  have hsq : (d+g)^2 ≤ (g*√p)^2 := by
    rw [mul_pow,Real.sq_sqrt hp0.le]
    exact hs.trans (mul_le_mul_of_nonneg_left hp (sq_nonneg _))
  have h := mul_le_mul_of_nonneg_right
    ((sq_le_sq₀ (add_nonneg hd hg.le) (mul_nonneg hg.le hsqrt.le)).mp hsq) hsqrt.le
  rw [← div_eq_mul_inv,div_le_div_iff₀ (by linarith) hsqrt]
  nlinarith only [h,mul_le_mul_of_nonneg_left h20 hg.le,Real.sq_sqrt hp0.le,
    congrArg (g*·) (Real.sq_sqrt hp0.le)]

private theorem band_sampling (k : Fin 310) (ordinary : Bool) (p : ℕ) (hp : (bandOf k).1 ≤ p) :
    ((if ordinary then 6 else 3):ℝ)/((p:ℝ)-20) ≤ (samplingPrice k ordinary:ℝ)*(√(p:ℝ))⁻¹ := by
  obtain ⟨hx,hg,ht⟩ := sampling_prices k ordinary
  apply sampling_gate (X := ((bandOf k).1:ℝ)) (by exact_mod_cast hx) (by exact_mod_cast hp)
    (by cases ordinary <;> norm_num) (by exact_mod_cast hg)
  have ht' := (Rat.cast_le (K := ℝ)).mpr ht
  cases ordinary <;> push_cast at ht' <;> exact ht'

theorem two_matching (k : Fin 310) (p : ℕ) [Fact p.Prime] (hp : (bandOf k).1 ≤ p)
    (hne : TailNonempty p) :
    let E := rowLaw2 (tailFieldLaws p hne) .E rfl .E
    ∀ b, (nuOf E).weight b ≠ 0 → FormBound (nubOf E b) (matchCov (kernelOf E E b))
      ((samplingPrice k true:ℝ)*(√(p:ℝ))⁻¹) := by
  intro E b hb
  have hw (ω) : E.weight ω = if JInj ω then 1/((injLabellings (ZMod p) (fieldGraph .E .E (Fin 2))).card:ℝ) else 0 := by
    change ((lam2 (tailFieldLaws p hne) .E .E).map (fun y => (rows0 y : Fin 3 → FieldTy.E.Obj × ZMod 2 → ZMod p))).weight ω = _
    rw [two0E_eq]
    exact edgeless_rows_weight _ (fieldGraph_EE_noEdge _) (hne.two .E .E) (Equiv.refl _) (cTwo .E) ω
  have hs := (sampling_prices k true).1.trans hp
  have h := Sampling.matching_form E hw card_EObj_two (by rw [ZMod.card]; omega) b hb
  rw [ZMod.card,show Fintype.card (FieldTy.E.Obj × ZMod 2) = 6 by decide] at h
  exact Blocks.FormBound.mono h (band_sampling k true p hp)

theorem one_matching (k : Fin 310) (p : ℕ) [Fact p.Prime] (hp : (bandOf k).1 ≤ p)
    (hne : TailNonempty p) :
    let E := rowLaw1 (tailFieldLaws p hne) .E rfl .E
    ∀ b, (nuOf E).weight b ≠ 0 → FormBound (nubOf E b) (matchCov (kernelOf E E b))
      ((samplingPrice k false:ℝ)*(√(p:ℝ))⁻¹) := by
  intro E b hb
  have hw (ω) : E.weight ω = if JInj ω then 1/((injLabellings (ZMod p) (fieldGraph .E .E (Fin 1))).card:ℝ) else 0 := by
    change ((lam1 (tailFieldLaws p hne) .E .E).map (fun y => (rows0 y : Fin 3 → FieldTy.E.Obj × Unit → ZMod p))).weight ω = _
    rw [one0E_eq]
    exact edgeless_rows_weight _ (fieldGraph_EE_noEdge _) (hne.one .E .E) (Equiv.refl _) (cOne .E) ω
  have hs := (sampling_prices k false).1.trans hp
  have h := Sampling.matching_form E hw card_EObj_one (by rw [ZMod.card]; omega) b hb
  rw [ZMod.card,show Fintype.card (FieldTy.E.Obj × Unit) = 3 by decide] at h
  exact Blocks.FormBound.mono h (band_sampling k false p hp)

end Sarkozy.RecordInduction.UpperPrime.JointRows
