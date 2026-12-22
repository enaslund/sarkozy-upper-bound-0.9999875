module

public import Supplement.SelectedMiddleCoherentLayerSoft
public import Supplement.SelectedMiddleCoherentLayerQuadratic

/-! After all quadratic and collision charges, the remaining coherent-layer
comparison uses only the linear 39-trace soft score. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.CoherentLayer
open Sarkozy.Labellings Sarkozy.Cuts Sarkozy.Recentering Sarkozy.SpectralD

variable {p : ℕ} [Fact p.Prime]

noncomputable def linearForm (hn : (injLabellings (ZMod p) L21.cut.G).Nonempty) :=
  kernelForm (L21.cut.halfLaw hn) (L21.cut.halfLaw hn) (fun x y=>Cx.prodKer L21.cut x y*traceScore x y)

theorem soft_score_forms (hn : (injLabellings (ZMod p) L21.cut.G).Nonempty) (f g) :
    softScoreForm hn f g=2*tilt*linearForm hn f g+tilt^2*quadraticForm hn f g := by
  unfold softScoreForm linearForm quadraticForm
  rw [←PositiveRoots.kernelForm_smul,←PositiveRoots.kernelForm_smul,←PositiveRoots.Layer.kernelForm_add_kernel]
  apply congrArg (fun K=>kernelForm _ _ K f g)
  funext x y
  unfold scoreChange traceScore;ring

/-- On the actual graph half law one needs a centered leading form V, with
the stated spectral interval, within 5400000/p of the tilted linear score.
Every soft quadratic, collision, normalization, and untilted charge in this
layer is supplied by the verified reductions. -/
def LinearTiltEstimates (p : ℕ) [Fact p.Prime] : Prop :=
  let r := (Real.sqrt p)⁻¹
  ∀ hn : (injLabellings (ZMod p) L21.cut.G).Nonempty,
    let μ := L21.cut.halfLaw hn
    ∃ V : ((L21.Half→ZMod p)→ℝ) →ₗ[ℝ] ((L21.Half→ZMod p)→ℝ) →ₗ[ℝ] ℝ,
      (∀ f, V f (fun _ => 1)=0) ∧
      (∀ f, μ.expect f=0 →
        -(z*(219/100)*gamma r*r)*nrm μ f^2 ≤ z*centeredOld hn f f+V f f ∧
        z*centeredOld hn f f+V f f ≤ (4*z*gamma r*r)*nrm μ f^2) ∧
      ∀ f g, |2*tilt*linearForm hn f g-V f g|≤(5400000/(p:ℝ))*nrm μ f*nrm μ g

theorem soft_of_linear (hp : 2^45≤p) (h3 : p%4=3) (w : WeilBound (ZMod p)) (four : Target.FourCycle)
    (hl : LinearTiltEstimates p) : SoftTiltEstimates p := by
  intro hn
  obtain ⟨V,kill,order,err⟩ := hl hn
  refine ⟨V,kill,order,?_⟩
  intro f g
  let μ := L21.cut.halfLaw hn
  have lin := err f g
  have quad := quadratic_form_bound hp h3 w four hn f g
  have e : softScoreForm hn f g-V f g=(2*tilt*linearForm hn f g-V f g)+tilt^2*quadraticForm hn f g := by rw [soft_score_forms];ring
  rw [e]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg (sq_nonneg (tilt:ℝ))]
  apply (add_le_add lin (mul_le_mul_of_nonneg_left quad (sq_nonneg (tilt:ℝ)))).trans
  change 5400000/(p:ℝ)*nrm μ f*nrm μ g+tilt^2*(140000/(p:ℝ)*nrm μ f*nrm μ g)≤5800000/(p:ℝ)*nrm μ f*nrm μ g
  have n := mul_nonneg (mul_nonneg (show 0≤(p:ℝ)⁻¹ by positivity) (nrm_nonneg μ f)) (nrm_nonneg μ g)
  simp only [tilt,div_eq_mul_inv];linarith only [n]

end Sarkozy.RecordInduction.MiddleRoot.CoherentLayer
