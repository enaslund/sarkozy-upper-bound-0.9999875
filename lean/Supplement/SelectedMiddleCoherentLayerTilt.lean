module

public import Supplement.SelectedMiddleCoherentLayerOld
public import Sarkozy.PositiveRoots.Chamber

/-! Removal of the untilted contribution from the coherent layer hypothesis. The only
physical error left here concerns the linear score and centered square of the score. -/
@[expose] public section

namespace Sarkozy.RecordInduction.MiddleRoot.CoherentLayer
open Sarkozy.Labellings Sarkozy.Cuts Sarkozy.Recentering Sarkozy.SpectralD Sarkozy.PartV
open Sarkozy.BlockAdapter Sarkozy.BlockInputs

variable {p : ℕ} [Fact p.Prime]

/-- The tilt-dependent part of the raw multiplier after subtracting its constant `z`. -/
noncomputable def scoreChange (x y : L21.cut.cut.Half→ZMod p) : ℝ :=
  let H := coherentScore p CoherentDictionary.dictionary39 (L21.cut.glue x y)
  2*tilt*H+tilt^2*(H^2-13/75)

theorem weight_split (x y : L21.cut.cut.Half→ZMod p) :
    weight p .coherent (L21.cut.glue x y) = z+scoreChange x y := by
  unfold weight coherentWeight scoreChange z eta tilt
  push_cast
  ring

variable (hn : (injLabellings (ZMod p) L21.cut.G).Nonempty)

noncomputable def scoreForm := kernelForm (L21.cut.halfLaw hn) (L21.cut.halfLaw hn)
  (fun x y => oldKernel x y*scoreChange x y)

noncomputable def layerMass :=
  Cx.Z0 L21.cut hn*(graphLaw L21.cut.G hn).expect (weight p .coherent)

theorem split_form (f g) :
    let μ := L21.cut.halfLaw hn
    layerMass hn*L21.cut.cutFormW hn (weight p .coherent) f g =
      z*kernelForm μ μ oldKernel f g+scoreForm hn f g := by
  dsimp only
  let w := weight p .coherent
  let μ := L21.cut.halfLaw hn
  have wpos := expect_pos_of_pos (graphLaw L21.cut.G hn) (weight_pos p .coherent)
  have hz := L21.cut.cutZ_pos hn
  change layerMass hn*kernelForm μ μ (wKer L21.cut hn w) f g = _
  rw [←PositiveRoots.kernelForm_smul,←PositiveRoots.kernelForm_smul]
  unfold scoreForm
  rw [←PositiveRoots.Layer.kernelForm_add_kernel]
  apply congrArg (fun K => kernelForm μ μ K f g)
  funext x y
  unfold layerMass Cx.Z0 wKer oldKernel
  dsimp only [w]
  field_simp
  rw [weight_split x y]
  ring

/-- Removing the old soft charge from the paper's sum leaves exactly the linear,
quadratic and collision charges from its displayed coefficient. -/
noncomputable def tiltError (q r : ℝ) := errorCoeff q r-1100*z/h q

/-- For each prime, only a centered tilt correction and its comparison with
the explicit old stars remain. The error compares the correction directly to
the linear-plus-quadratic score on the physical glued labels. -/
def TiltEstimates (p : ℕ) [Fact p.Prime] : Prop :=
  let q := (p:ℝ)⁻¹
  let r := (Real.sqrt p)⁻¹
  ∀ hn : (injLabellings (ZMod p) L21.cut.G).Nonempty,
    let μ := L21.cut.halfLaw hn
    ∃ V : ((L21.cut.cut.Half→ZMod p)→ℝ) →ₗ[ℝ] ((L21.cut.cut.Half→ZMod p)→ℝ) →ₗ[ℝ] ℝ,
      (∀ f, V f (fun _ => 1)=0) ∧
      (∀ f, μ.expect f=0 →
        -(z*(219/100)*gamma r*r)*nrm μ f^2 ≤ z*centeredOld hn f f+V f f ∧
        z*centeredOld hn f f+V f f ≤ (4*z*gamma r*r)*nrm μ f^2) ∧
      ∀ f g, |scoreForm hn f g-V f g|≤tiltError q r*q*nrm μ f*nrm μ g

theorem raw_of_tilt (hp : 2^45≤p) (w : WeilBound (ZMod p)) (tilted : TiltEstimates p) :
    AtPrimeRaw p := by
  obtain ⟨rpos,heq,hqQ,_⟩ := prime_radius hp
  let q := (p:ℝ)⁻¹
  let r := (Real.sqrt p)⁻¹
  have q0 : 0≤q := by dsimp only [q]; positivity
  have hpos : 0<h q := by
    have HQ : (0:ℝ)<1-9*Q := by norm_num [Q]
    unfold h; dsimp only [q]; linarith only [hqQ,HQ]
  have hle : h q≤1 := by unfold h; linarith only [q0]
  have z0 : 0≤(z:ℝ) := by norm_num [z,eta,tilt]
  have allow : 767*z≤1100*z/h q := by
    apply (le_div_iff₀ hpos).mpr
    linarith only [mul_le_mul_of_nonneg_left hle (show 0≤767*(z:ℝ) by positivity),z0]
  change ∀ hn : (injLabellings (ZMod p) L21.cut.G).Nonempty,
    RawExpansion (L21.cut.halfLaw hn) (L21.cut.cutFormW hn (weight p .coherent)) q r
  intro hn
  obtain ⟨V,kill,order,rem⟩ := tilted hn
  refine ⟨layerMass hn,(z:ℝ) • centeredOld hn+V,?_,order,?_⟩
  · intro f
    change z*centeredOld hn f (fun _ => 1)+V f (fun _ => 1)=0
    rw [centeredOld_kills_constants hn (by omega) w,kill,mul_zero,add_zero]
  · intro f g
    let μ := L21.cut.halfLaw hn
    let a := kernelForm μ μ oldKernel f g-μ.expect f*μ.expect g-centeredOld hn f g
    let b := scoreForm hn f g-V f g
    have oa := untilted_error hn (by omega) w f g
    have ob := rem f g
    change |a|≤(767/(p:ℝ))*nrm μ f*nrm μ g at oa
    change |b|≤tiltError q r*q*nrm μ f*nrm μ g at ob
    change |layerMass hn*L21.cut.cutFormW hn _ f g-z*μ.expect f*μ.expect g-
      (z*centeredOld hn f g+V f g)|≤errorCoeff q r*q*nrm μ f*nrm μ g
    rw [split_form]
    have e : z*kernelForm μ μ oldKernel f g+scoreForm hn f g-z*μ.expect f*μ.expect g-
      (z*centeredOld hn f g+V f g)=z*a+b := by unfold a b; ring
    rw [e]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg z0]
    have n := mul_nonneg (mul_nonneg q0 (Real.sqrt_nonneg (ip μ f f))) (Real.sqrt_nonneg (ip μ g g))
    change 0≤q*nrm μ f*nrm μ g at n
    change |a|≤767*q*nrm μ f*nrm μ g at oa
    unfold tiltError at ob
    linarith only [mul_le_mul_of_nonneg_left oa z0,ob,mul_le_mul_of_nonneg_right allow n]

theorem selected_of_tilt (hp : pieceStart 32≤p) (w : WeilBound (ZMod p)) (tilted : TiltEstimates p) :
    AtPrime 32 .layer p :=
  selected hp (raw_of_tilt ((by decide +kernel : pieceStart 32=2^45) ▸ hp) w tilted)

end Sarkozy.RecordInduction.MiddleRoot.CoherentLayer
