module

public import Supplement.SelectedMiddleCoherentLayerFrameUpper
public import Supplement.SelectedMiddleCoherentLayerMeanPhysical
public import Supplement.SelectedMiddleCoherentLayerMeanCoefficient
public import Sarkozy.PositiveRoots.CoherentLeadingSectors

/-! The nonconstant auxiliary sector uses the signed layer gate and a
Schur upper bound. The invariant sector uses the physical mixed-mean
analysis frame. Translation averaging splits the test energy exactly. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.CoherentLayer.Frame
open Finset Sarkozy.PartV Sarkozy.Labellings Sarkozy.SpectralC Sarkozy.SpectralD
open Sarkozy.SpectralD.StarMatrix Sarkozy.PositiveRoots Sarkozy.PositiveRoots.CoherentFrame
open scoped ComplexConjugate

variable {p : ℕ} [Fact p.Prime]

theorem invariant_norm (hp : 2^24≤p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (hn : (injLabellings (ZMod p) L21.cut.G).Nonempty) (f : (Fin 6→ZMod p)→ℂ) :
    ‖meanForm (sixLaw hn).weight f f‖≤(5/6*rp p)*∑ x,(sixLaw hn).weight x*‖f x‖^2 := by
  let H := fun i=>meanStarAdj (sixLaw hn).weight (meanSupport .layer i) f
  have b := mean_norm H H
  have n : 0≤∑ i,‖H i‖^2 := sum_nonneg (fun _ _=>sq_nonneg _)
  rw [vnorm,mul_assoc,Real.mul_self_sqrt n] at b
  have h := MeanFrame.mean_analysis hp h3 w hn f
  rw [invariant_matrix,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (rp_nonneg (p:=p))]
  have pay := (mul_le_mul_of_nonneg_left (b.trans (mul_le_mul_of_nonneg_left h (by norm_num))) (inv_nonneg.mpr (rp_nonneg (p:=p))))
  apply pay.trans_eq
  have r : (rp p)≠0 := by exact_mod_cast (rp_ne_zero (p:=p))
  rw [←rp_sq (p:=p)];field_simp;ring

theorem spectral_order (hp : 2^24≤p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (hn : (injLabellings (ZMod p) L21.cut.G).Nonempty) (t : ℝ) (h0 : 0≤t) (h1 : t≤12/5)
    (f : (Fin 6→ZMod p)→ℂ) (hf : muE (sixLaw hn).weight f=0) :
    let μ := (sixLaw hn).weight
    let E := ∑ x,μ x*‖f x‖^2;
    -((219/100)*gamma (rp p)*rp p)*E ≤ (bil μ f (unscaledLeading t) f).re ∧
      (bil μ f (unscaledLeading t) f).re ≤ (4*gamma (rp p)*rp p)*E := by
  intro μ E
  let r := rp p
  have r0 : 0≤r := rp_nonneg
  have inv := graphWeight_inv graph21 (graph_nonempty hn)
  have tr (c x) : μ (affLab 1 c x)=μ x := inv 1 c x one_ne_zero isSquare_one'
  let f₀ := translationAverage f
  let f₁ := translationResidual f
  let E₀ := ∑ x,μ x*‖f₀ x‖^2
  let E₁ := ∑ x,μ x*‖f₁ x‖^2
  have n0 : 0≤E₀ := sum_nonneg (fun _ _=>mul_nonneg ((sixLaw hn).nonneg _) (sq_nonneg _))
  have n1 : 0≤E₁ := sum_nonneg (fun _ _=>mul_nonneg ((sixLaw hn).nonneg _) (sq_nonneg _))
  have energy : E₁+E₀=E := translation_energy_split μ tr f
  change muE μ f=0 at hf
  have c : cent μ f=f := by funext x;simp only [cent,hf,sub_zero]
  have var : leadingForm .layer t μ f₁=leadingForm .layer t μ f := by
    unfold leadingForm f₁;rw [featAdj_residual μ inv]
  have im : meanForm μ f₀ f₀=meanForm μ f f := by
    unfold meanForm f₀;simp only [meanStarAdj_average μ tr]
  have factor := leading_identity (by omega : p≠2) h3 μ (sixLaw hn).total inv t f
  rw [c,←var,←im] at factor
  rw [factor,Complex.add_re,Complex.re_ofReal_mul]
  have low := graph_layer_lower w (by omega : 4096≤p) h3 graph21 (graph_nonempty hn) degree21 h0 h1 f₁
  have up := upper_nonconstant (by omega : 4096≤p) h3 w (graph_nonempty hn) h0 h1 f₁
  change -(r*(219/100)*(1+434*r))*E₁ ≤ (leadingForm .layer t μ f₁).re at low
  change (leadingForm .layer t μ f₁).re ≤ (r*3*(1+434*r))*E₁ at up
  have mn := invariant_norm hp h3 w hn f₀
  change ‖meanForm μ f₀ f₀‖≤(5/6*r)*E₀ at mn
  have mabs := (Complex.abs_re_le_norm _).trans mn
  have til := mul_le_mul_of_nonneg_left mabs (CoherentParameters.strength_nonneg h0)
  have tp := mul_le_mul_of_nonneg_right (CoherentParameters.strength_le_endpoint h1) (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤5/6) r0) n0)
  have price : |CoherentParameters.strength t*(meanForm μ f₀ f₀).re|≤2*r*E₀ := by
    rw [abs_mul,abs_of_nonneg (CoherentParameters.strength_nonneg h0)]
    exact (til.trans tp).trans (by nlinarith only [mul_nonneg r0 n0])
  have hp₀ := abs_le.mp price
  change -((219/100)*gamma r*r)*E ≤ _ ∧ _≤(4*gamma r*r)*E
  rw [←energy]
  unfold gamma
  constructor <;> nlinarith only [low,up,hp₀.1,hp₀.2,mul_nonneg r0 n0,mul_nonneg r0 n1,
    mul_nonneg (sq_nonneg r) n0,mul_nonneg (sq_nonneg r) n1]

end Sarkozy.RecordInduction.MiddleRoot.CoherentLayer.Frame
