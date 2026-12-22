module

public import Supplement.SelectedMiddleCoherentLayerCollisionScore

/-! The physical coherent tilt after the proved collision deletion. Only the
six-label soft character product occurs in the remaining comparison. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.CoherentLayer
open Sarkozy.Labellings Sarkozy.Cuts Sarkozy.Recentering Sarkozy.SpectralD Sarkozy.PartV
open Sarkozy.BlockAdapter Sarkozy.BlockInputs

variable {p : ℕ} [Fact p.Prime]

noncomputable def softScoreForm (hn : (injLabellings (ZMod p) L21.cut.G).Nonempty) :=
  kernelForm (L21.cut.halfLaw hn) (L21.cut.halfLaw hn)
    (fun x y => Cx.prodKer L21.cut x y * scoreChange x y)

theorem score_soft_split (hp : p ≠ 2) (hn : (injLabellings (ZMod p) L21.cut.G).Nonempty) (f g) :
    let μ := L21.cut.halfLaw hn
    softScoreForm hn f g=scoreForm hn f g +
      kernelForm μ μ (fun x y => Cx.collKer L21.cut x y*scoreChange x y) f g := by
  dsimp only
  unfold softScoreForm scoreForm
  rw [←PositiveRoots.Layer.kernelForm_add_kernel]
  apply congrArg (fun K => kernelForm _ _ K f g)
  funext x y
  unfold oldKernel
  rw [Cx.cutK_expansion _ hp]
  ring

omit [Fact p.Prime] in
/-- Constants are rounded down in this lower estimate: the top-level error is
an upper budget, so the simple soft test can spend at most this amount. -/
theorem tilt_allowance (hp : 2^45 ≤ p) :
    6000000 ≤ tiltError (p:ℝ)⁻¹ (Real.sqrt p)⁻¹ := by
  let q := (p:ℝ)⁻¹
  let r := (Real.sqrt p)⁻¹
  have ⟨hr,_,hq,_⟩ := prime_radius hp
  change q ≤ (Q:ℝ) at hq
  have q0 : 0≤q := by dsimp [q]; positivity
  have r0 : 0≤r := hr.le
  have D : 0 < 1-q^2 := by
    have H : (Q:ℝ)^2<1 := by norm_num [Q]
    linarith only [pow_le_pow_left₀ q0 hq 2,H]
  have d8 : 8≤density q := by
    unfold density
    apply (le_div_iff₀ D).mpr
    linarith only [sq_nonneg q]
  have h1 : 0<h q := by
    unfold h
    have H : (Q:ℝ)<1/9 := by norm_num [Q]
    linarith only [hq,H]
  have h2 : h q≤1 := by unfold h; linarith only [q0]
  have up (k : ℕ) : 1≤(1+q)^k := one_le_pow₀ (by linarith only [q0])
  have m : 8≤rowCap q := by
    unfold rowCap
    exact (mul_le_mul d8 (up 3) (by norm_num) (by linarith only [d8])).trans_eq' (by ring)
  have wcap : 597 ≤ weightCap r := by
    unfold weightCap eta tilt
    nlinarith only [r0,sq_nonneg r]
  have d2 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤8) d8 2
  have dpos : 0≤(density q)^2 := sq_nonneg _
  have d5 := mul_le_mul d2 (up 5) (by norm_num) dpos
  have bracket : 7680≤384*rowCap q+72*density q^2*(1+q)^5 := by linarith only [m,d5]
  have priced := mul_le_mul wcap bracket (by norm_num) (by linarith only [wcap])
  change 6000000 ≤ errorCoeff q r-1100*z/h q
  unfold errorCoeff
  dsimp only
  rw [←sub_div]
  apply (le_div_iff₀ h1).mpr
  have extra : 0≤9830400*density q^2*((1+eta)*q^2+2*tilt*(13/5)*q*r+tilt^2*(13/5)^2*q) := by
    unfold eta tilt; positivity
  unfold tilt at extra ⊢
  linarith only [priced,extra,h2]

/-- Remaining coherent layer input. Both estimates use the actual graph half
law. The scalar comparison uses the soft product without collision deletion. -/
def SoftTiltEstimates (p : ℕ) [Fact p.Prime] : Prop :=
  let r := (Real.sqrt p)⁻¹
  ∀ hn : (injLabellings (ZMod p) L21.cut.G).Nonempty,
    let μ := L21.cut.halfLaw hn
    ∃ V : ((L21.Half→ZMod p)→ℝ) →ₗ[ℝ] ((L21.Half→ZMod p)→ℝ) →ₗ[ℝ] ℝ,
      (∀ f, V f (fun _ => 1)=0) ∧
      (∀ f, μ.expect f=0 →
        -(z*(219/100)*gamma r*r)*nrm μ f^2 ≤ z*centeredOld hn f f+V f f ∧
        z*centeredOld hn f f+V f f ≤ (4*z*gamma r*r)*nrm μ f^2) ∧
      ∀ f g, |softScoreForm hn f g-V f g|≤(5800000/(p:ℝ))*nrm μ f*nrm μ g

theorem tilt_of_soft (hp : 2^45≤p) (w : WeilBound (ZMod p)) (hS : SoftTiltEstimates p) :
    TiltEstimates p := by
  intro hn
  obtain ⟨V,kill,order,err⟩ := hS hn
  refine ⟨V,kill,order,?_⟩
  intro f g
  let μ := L21.cut.halfLaw hn
  let E := kernelForm μ μ (fun x y=>Cx.collKer L21.cut x y*scoreChange x y) f g
  have split := score_soft_split (by omega : p ≠ 2) hn f g
  change softScoreForm hn f g = scoreForm hn f g+E at split
  have e : scoreForm hn f g-V f g=(softScoreForm hn f g-V f g)-E := by linarith only [split]
  rw [e]
  apply (abs_sub _ _).trans
  have c := weighted_collision hn hp w f g
  change |E| ≤ (200000/(p:ℝ))*nrm μ f*nrm μ g at c
  apply (add_le_add (err f g) c).trans
  calc _ = 6000000*(p:ℝ)⁻¹*nrm μ f*nrm μ g := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
         (mul_le_mul_of_nonneg_right (tilt_allowance hp) (by positivity)) (nrm_nonneg μ f)) (nrm_nonneg μ g)

end Sarkozy.RecordInduction.MiddleRoot.CoherentLayer
