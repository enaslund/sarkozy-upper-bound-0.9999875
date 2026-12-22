module

public import Supplement.SelectedMiddleCoherentLayerRawRow

/-! A concrete leading-order test on the physical six-label law. The
approximating bilinear form is the right-centered raw score, whose norm
error is already bounded by the mask expansion and its proved row estimate. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.CoherentLayer
open Sarkozy.Labellings Sarkozy.Cuts Sarkozy.Recentering Sarkozy.SpectralD

variable {p : ℕ} [Fact p.Prime]

/-- The remaining test concerns the explicit twelve-edge old stars and the
unweighted 39 character traces, on functions of physical mean zero. -/
def RawOrder (p : ℕ) [Fact p.Prime] : Prop :=
  let r := (Real.sqrt p)⁻¹
  ∀ hn : (injLabellings (ZMod p) L21.cut.G).Nonempty, ∀ f : (L21.Half→ZMod p)→ℝ,
    let μ := L21.cut.halfLaw hn
    μ.expect f=0 →
    -(z*(219/100)*gamma r*r)*nrm μ f^2 ≤ z*centeredOld hn f f+2*tilt*rawForm hn f f ∧
    z*centeredOld hn f f+2*tilt*rawForm hn f f ≤ (4*z*gamma r*r)*nrm μ f^2

noncomputable def centeredRaw (hn : (injLabellings (ZMod p) L21.cut.G).Nonempty) :=
  let μ := L21.cut.halfLaw hn
  kernelForm μ μ (fun x y=>2*tilt*(traceScore x y-μ.expect (traceScore x)))

theorem centeredRaw_apply (hn : (injLabellings (ZMod p) L21.cut.G).Nonempty) (f g) :
    centeredRaw hn f g = 2*tilt*(rawForm hn f g-rawForm hn f (fun _=>1)*(L21.cut.halfLaw hn).expect g) := by
  let μ := L21.cut.halfLaw hn
  unfold centeredRaw
  rw [PositiveRoots.kernelForm_smul]
  unfold rawForm
  simp only [kernelForm_apply,mul_one,sub_mul,FiniteLaw.expect_sub,FiniteLaw.expect_const_mul,
    mul_sub,←mul_assoc,FiniteLaw.expect_mul_const]

theorem linear_of_rawOrder (hp : 2^24≤p) (w : WeilBound (ZMod p)) (h : RawOrder p) : LinearTiltEstimates p := by
  intro hn
  let μ := L21.cut.halfLaw hn
  refine ⟨centeredRaw hn,?_,?_,?_⟩
  · intro f;rw [centeredRaw_apply,FiniteLaw.expect_const,mul_one,sub_self,mul_zero]
  · intro f hf
    have eq : centeredRaw hn f f=2*tilt*rawForm hn f f := by rw [centeredRaw_apply,hf,mul_zero,sub_zero]
    rw [eq];exact h hn f hf
  · intro f g
    let D := kernelForm μ μ (fun x y=>(Cx.prodKer L21.cut x y-1)*traceScore x y) f g
    have e : linearForm hn f g = rawForm hn f g + D := by
      unfold D rawForm linearForm
      rw [←PositiveRoots.Layer.kernelForm_add_kernel]
      apply congrArg (fun K=>kernelForm μ μ K f g)
      funext x y;ring
    have split : 2*tilt*linearForm hn f g-centeredRaw hn f g=
        (2*tilt)*(D+rawForm hn f (fun _=>1)*μ.expect g) := by rw [e,centeredRaw_apply];ring
    have d := Matching.linear_error hp w hn f g
    change |D|≤(692055/(p:ℝ))*nrm μ f*nrm μ g at d
    have rem := mul_le_mul (raw_constant hp w hn f) (abs_expect_le_nrm μ g) (abs_nonneg _) (mul_nonneg (by positivity) (nrm_nonneg _ _))
    rw [←abs_mul] at rem
    rw [split,abs_mul,abs_of_nonneg (show 0≤2*(tilt:ℝ) by norm_num [tilt])]
    apply (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add d rem)) (by norm_num [tilt])).trans
    change 2*tilt*(692055/(p:ℝ)*nrm μ f*nrm μ g+260/(p:ℝ)*nrm μ f*nrm μ g)≤5400000/(p:ℝ)*nrm μ f*nrm μ g
    have nonneg := mul_nonneg (mul_nonneg (show 0≤(p:ℝ)⁻¹ by positivity) (nrm_nonneg μ f)) (nrm_nonneg μ g)
    simp only [tilt,div_eq_mul_inv];linarith only [nonneg]

end Sarkozy.RecordInduction.MiddleRoot.CoherentLayer
