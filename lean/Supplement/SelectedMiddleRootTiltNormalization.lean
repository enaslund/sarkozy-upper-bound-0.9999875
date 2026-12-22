module

public import Supplement.SelectedMiddleRootTiltMass
public import Supplement.SelectedMiddleL21Normalization
public import Supplement.MiddleRootTensor

/-! The actual denominator of the reweighted layer operator for the six selected
individual-square laws satisfies the product lower bound of the positive-root proposition. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.Tilt
open Finset Sarkozy.Labellings Sarkozy.PartV Sarkozy.PositiveRoots Sarkozy.RecordInduction.Selected

/-- The direct L21 normalizer bound on the induced half law covers the uniform
normalizer used by the individual-square argument. -/
theorem uniform_normalizer {p : ℕ} [Fact p.Prime] (hp : 2^30 ≤ p) (w : WeilBound (ZMod p))
    (hn : (injLabellings (ZMod p) L21.cut.G).Nonempty) :
    Layer.Zm (1/(p:ℝ)) (1/Real.sqrt (p:ℝ)) ≤ SpectralD.Cx.Z0 L21.cut hn := by
  let q := 1/(p:ℝ)
  let r := 1/Real.sqrt (p:ℝ)
  obtain ⟨hq0,hq,hr0,hr,_⟩ := Layer.qr_of_ge (show (2:ℝ)^30 ≤ p by exact_mod_cast hp)
  have hq1 : q < 1 := lt_of_le_of_lt hq (by norm_num)
  have hb : 0 ≤ Layer.bF q r := (by norm_num : (0:ℝ) ≤ 6).trans (Layer.bF_ge_six hq0 hq1 hr0)
  have hb' := Layer.bF_lt hq0 hq hr
  have hbq : Layer.bF q r*q ≤ 1 := (mul_le_mul hb'.le hq hq0 (by norm_num)).trans (by norm_num)
  have hsq : (1-Layer.bF q r*q)^2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ (sub_nonneg.mpr hbq)
      (sub_le_self 1 (mul_nonneg hb hq0)) 2
  have hd : 8 ≤ Layer.dMu q := calc
    (8:ℝ) = Layer.dMu 0 := by norm_num [Layer.dMu]
    _ ≤ _ := Layer.dMu_mono (by norm_num) hq0 hq1
  have hM : 8 ≤ Layer.MPhi q := by
    unfold Layer.MPhi
    calc (8:ℝ) = 8*1 := (mul_one _).symm
         _ ≤ _ := mul_le_mul hd (one_le_pow₀ (by linarith only [hq0])) zero_le_one (by linarith only [hd])
  have hrest : (767:ℝ) ≤ 18*Layer.MPhi q^2 + 384*Layer.MPhi q + 72*Layer.dMu q^2*(1+q)^5 := by
    have hz : 0 ≤ 72*Layer.dMu q^2*(1+q)^5 := by positivity
    linarith only [hM,sq_nonneg (Layer.MPhi q),hz]
  have hZ : Layer.Zm q r ≤ 1 - q*767 := sub_le_sub hsq (mul_le_mul_of_nonneg_left hrest hq0)
  calc Layer.Zm q r ≤ 1-q*767 := hZ
       _ = 1-767/(p:ℝ) := by dsimp only [q]; ring
       _ ≤ _ := L21.normalization (by omega) w hn

private theorem individual_data : ∀ i : Fin 33,
    (match root i with
     | .individual u => decide (0 ≤ u ∧ u ≤ 1 ∧ 2^30 ≤ pieceStart i)
     | _ => true) = true := by decide +kernel

/-- Bounds for the coefficient and starting prime of each selected individual-square interval. -/
theorem individual_parameters (i : Fin 33) {u : ℚ} (hu : root i = .individual u) :
    0 ≤ u ∧ u ≤ 1 ∧ 2^30 ≤ pieceStart i := by
  have hd := individual_data i
  rw [hu] at hd
  exact of_decide_eq_true hd

/-- The published denominator on every selected individual-square interval.
The factor `2^crossPairs.card` converts the graph indicator to the raw character kernel. -/
theorem selected_layer_normalizer (i : Fin 33) {u : ℚ} (hu : root i = .individual u)
    {p : ℕ} [Fact p.Prime] (hp : pieceStart i ≤ p) (h3 : p % 4 = 3) (w : WeilBound (ZMod p))
    (hn : (injLabellings (ZMod p) L21.cut.G).Nonempty) :
    let q := 1/(p:ℝ)
    let r := 1/Real.sqrt (p:ℝ)
    Layer.zI u q r * Layer.Zm q r ≤ 2^L21.cut.crossPairs.card *
      (L21.cut.cutZ hn * (graphLaw L21.cut.G hn).expect (weight p (root i))) := by
  dsimp only
  obtain ⟨hu0,hu1,hstart⟩ := individual_parameters i hu
  have hp30 := hstart.trans hp
  obtain ⟨hq0,hq,hr0,hr,_⟩ := Layer.qr_of_ge (show (2:ℝ)^30 ≤ p by exact_mod_cast hp30)
  have hm := individual_mass (p:=p) (by omega) h3 w hn u hu0
  have hZ := uniform_normalizer hp30 w hn
  have hz := Layer.zI_pos (by exact_mod_cast hu1 : (u:ℝ) ≤ 1) hq0 hq hr0 hr
  have hZ0 := (by norm_num : (0:ℝ) ≤ 99999/100000).trans (Layer.Zm_ge hq0 hq hr0 hr)
  rw [hu]
  calc _ ≤ (graphLaw L21.cut.G hn).expect (individualWeight p u) * SpectralD.Cx.Z0 L21.cut hn :=
         mul_le_mul hm hZ hZ0 (hz.le.trans hm)
       _ = _ := by unfold SpectralD.Cx.Z0 weight; ring

/-- Physical numerator of the weighted layer operator, on raw character scale. -/
noncomputable def numerator {p : ℕ} [Fact p.Prime] (s : Root)
    (x y : L21.Half → ZMod p) : ℝ :=
  2^L21.cut.crossPairs.card * (L21.cut.cutK x y * weight p s (L21.cut.glue x y))

theorem numerator_mass {p : ℕ} [Fact p.Prime] (s : Root)
    (hn : (injLabellings (ZMod p) L21.cut.G).Nonempty) :
    Cuts.kmass (L21.cut.halfLaw hn) (numerator s) = 2^L21.cut.crossPairs.card *
      (L21.cut.cutZ hn * (graphLaw L21.cut.G hn).expect (weight p s)) := by
  let μ := L21.cut.halfLaw hn
  let A : ℝ := 2^L21.cut.crossPairs.card
  have h := L21.cut.expect_halves hn (fun x y => weight p s (L21.cut.glue x y))
  simp only [L21.cut.glue_halves] at h
  have hw := (eq_div_iff (L21.cut.cutZ_pos hn).ne').mp h
  calc _ = (μ.product μ).expect (fun v => A * (L21.cut.cutK v.1 v.2 * weight p s (L21.cut.glue v.1 v.2))) :=
         (FiniteLaw.expect_product _ _ _).symm
       _ = _ := by rw [FiniteLaw.expect_const_mul,← hw,mul_comm ((graphLaw _ _).expect _)]

/-- The normalized physical numerator is the kernel used at the selected endpoint. -/
theorem cutOp_eq_wKer {p : ℕ} [Fact p.Prime] (s : Root)
    (hn : (injLabellings (ZMod p) L21.cut.G).Nonempty) :
    Layer.cutOp (L21.cut.halfLaw hn) (numerator s) = BlockInputs.wKer L21.cut hn (weight p s) := by
  funext x y
  unfold Layer.cutOp
  rw [numerator_mass]
  unfold numerator BlockInputs.wKer
  rw [mul_div_mul_left _ _ (by positivity : (2:ℝ)^L21.cut.crossPairs.card ≠ 0),mul_comm]

/-- The physical kernel supplies the mass hypothesis of the positive-root layer proposition. -/
theorem selected_raw_mass (i : Fin 33) {u : ℚ} (hu : root i = .individual u)
    {p : ℕ} [Fact p.Prime] (hp : pieceStart i ≤ p) (h3 : p % 4 = 3) (w : WeilBound (ZMod p))
    (hn : (injLabellings (ZMod p) L21.cut.G).Nonempty) :
    let q := 1/(p:ℝ)
    let r := 1/Real.sqrt (p:ℝ)
    Layer.zI u q r * Layer.Zm q r ≤ Cuts.kmass (L21.cut.halfLaw hn) (numerator (root i)) := by
  dsimp only
  rw [numerator_mass]
  exact selected_layer_normalizer i hu hp h3 w hn

end Sarkozy.RecordInduction.MiddleRoot.Tilt
