module

public import Supplement.SelectedMiddleCoherentLayerFrameSectors
public import Supplement.SelectedMiddleCoherentLayerStarChart
public import Supplement.SelectedMiddleCoherentLayerRawOrder
public import Sarkozy.SpectralD.StarMatrixReal

/-! The signed order and the linear error for the actual physical L21 test.
The finite-field estimates use the quadratic-character Weil bound. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.CoherentLayer
open Sarkozy.Labellings Sarkozy.Cuts Sarkozy.Recentering Sarkozy.SpectralC Sarkozy.SpectralD
open Sarkozy.SpectralD.StarMatrix Sarkozy.PositiveRoots

variable {p : ℕ} [Fact p.Prime]

theorem raw_order (hp : 2^24≤p) (h3 : p%4=3) (w : WeilBound (ZMod p)) : RawOrder p := by
  intro hn f μ hf
  let ν := Frame.sixLaw hn
  let F := f ∘ Matching.labels.symm
  let Fc := fun x=>(F x:ℂ)
  have zero : ν.expect F=0 := (Frame.law_expect hn f).symm.trans hf
  have zc : muE ν.weight Fc=0 := by rw [show muE ν.weight Fc=(ν.expect F:ℂ) from muE_ofReal ν F,zero,Complex.ofReal_zero]
  have bound := Frame.spectral_order hp h3 w hn (tilt:ℝ) (by norm_num [tilt]) (by norm_num [tilt]) Fc zc
  have coeff : z*CoherentParameters.strength (tilt:ℝ)=2*tilt := by
    norm_num [z,eta,tilt,CoherentParameters.strength,CoherentParameters.mass]
  have form : (bil ν.weight Fc (Frame.unscaledLeading tilt) Fc).re =
      centeredOld hn f f+CoherentParameters.strength tilt*rawForm hn f f := by
    rw [show bil ν.weight Fc (Frame.unscaledLeading tilt) Fc=(kernelForm ν ν (Frame.unscaledLeading tilt) F F:ℂ)
      from bil_ofReal ν _ F F,Complex.ofReal_re]
    have old : oldStars hn f f=kernelForm ν ν (softStarPart Frame.sign21) F F := by
      unfold oldStars
      rw [Frame.law_form]
      simp only [Frame.physical_old_stars h3,Equiv.apply_symm_apply]
      rfl
    have raw : rawForm hn f f=kernelForm ν ν Frame.rawScore F F :=
      Frame.law_form hn traceScore f f
    have oldc : centeredOld hn f f=oldStars hn f f := by
      change oldStars hn f f-starMass hn*rank hn f f=_
      rw [show rank hn f f=μ.expect f*μ.expect f from PositiveRoots.Layer.kernelForm_const_one μ f f,hf]
      ring
    rw [oldc,old,raw]
    unfold Frame.unscaledLeading
    rw [PositiveRoots.Layer.kernelForm_add_kernel,PositiveRoots.kernelForm_smul]
  have energy : (∑ x,ν.weight x*‖Fc x‖^2)=nrm μ f^2 := (Frame.law_energy hn f).symm
  change -((219/100)*gamma (rp p)*rp p)*(∑ x,ν.weight x*‖Fc x‖^2) ≤ _ ∧
    (bil ν.weight Fc (Frame.unscaledLeading tilt) Fc).re ≤ (4*gamma (rp p)*rp p)*(∑ x,ν.weight x*‖Fc x‖^2) at bound
  rw [energy,form] at bound
  have z0 : 0≤(z:ℝ) := by norm_num [z,eta,tilt]
  have low := mul_le_mul_of_nonneg_left bound.1 z0
  have up := mul_le_mul_of_nonneg_left bound.2 z0
  rw [mul_add,←mul_assoc z (CoherentParameters.strength tilt),coeff] at low up
  change -(z*(219/100)*gamma (rp p)*rp p)*nrm μ f^2 ≤ _ ∧ _ ≤ (4*z*gamma (rp p)*rp p)*nrm μ f^2
  constructor <;> linarith only [low,up]

theorem linear_verified (hp : 2^24≤p) (h3 : p%4=3) (w : WeilBound (ZMod p)) :
    LinearTiltEstimates p := linear_of_rawOrder hp w (raw_order hp h3 w)

end Sarkozy.RecordInduction.MiddleRoot.CoherentLayer
