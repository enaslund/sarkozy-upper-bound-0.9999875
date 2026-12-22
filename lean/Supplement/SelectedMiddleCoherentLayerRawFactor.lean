module

public import Supplement.SelectedMiddleCoherentLayerRawMatrix
public import Supplement.SelectedMiddleCoherentLayerRawRow

/-! Component-by-component factorization of the physical normalized score
into its nonconstant-auxiliary feature matrix and its invariant mean matrix. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.CoherentLayer.Frame
open Finset Sarkozy.PartV Sarkozy.PartV.CoherentDictionary Sarkozy.SpectralC Sarkozy.SpectralD
open Sarkozy.SpectralD.StarMatrix Sarkozy.PositiveRoots Sarkozy.PositiveRoots.CoherentFrame
open scoped BigOperators ComplexConjugate
local notation "𝒮₆" => StarMatrix.supports (Fin 6)

variable {p : ℕ} [Fact p.Prime]

noncomputable def rawScore (x y : Fin 6→ZMod p) := traceScore (Matching.labels.symm x) (Matching.labels.symm y)

theorem trace_pair (S : Support) (x y : Fin 6→ZMod p) :
    trace S (L21.cut.glue (Matching.labels.symm x) (Matching.labels.symm y))/(p:ℝ) =
      tracePair (halfSupport false S) (halfSupport true S) x y := by
  rw [Matching.unit_trace,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  have e (b : Bool) (u : Fin 6→ZMod p) (t : ZMod p) : Matching.rawFeature (Matching.halfFeature b S) u t=psi (halfSupport b S) t u := by
    unfold Matching.rawFeature psi halfSupport
    rw [prod_filter]
    rfl
  simp only [Sarkozy.Recentering.ip,SpectralC.TwoLabel.fieldLaw,FiniteLaw.expect_uniform,ZMod.card,e,tracePair,div_eq_mul_inv,mul_comm]

theorem raw_score (x y : Fin 6→ZMod p) :
    rawScore x y = (dictionary39.map fun sc=>(sc.2:ℝ)*(rp p)⁻¹*tracePair (halfSupport false sc.1) (halfSupport true sc.1) x y).sum := by
  change Real.sqrt p*(dictionary39.map fun sc=>(sc.2:ℝ)*(trace sc.1 (L21.cut.glue (Matching.labels.symm x) (Matching.labels.symm y))/(p:ℝ))).sum=_
  simp_rw [trace_pair]
  rw [←List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left;intro sc _
  unfold rp;rw [inv_inv];ring

theorem trace_factor (μ : (Fin 6 → ZMod p) → ℝ)
    (sc : Support × ℚ) (hsc : sc ∈ dictionary39) (g f : (Fin 6 → ZMod p) → ℂ) :
    bil μ g (fun x y => (rp p)⁻¹ *
      tracePair (halfSupport false sc.1) (halfSupport true sc.1) x y) f =
      (rp p : ℂ) * ip (featAdj μ 𝒮₆ g (auxFeature false sc.1))
        (featAdj μ 𝒮₆ f (auxFeature true sc.1)) +
      (rp p : ℂ)⁻¹ * conj (meanStarAdj μ (halfSupport false sc.1) g) *
        meanStarAdj μ (halfSupport true sc.1) f := by
  have hL : 2 ≤ (halfSupport false sc.1).card := by
    have := Matching.halfFeature_size sc hsc false
    change 3≤(halfSupport false sc.1).card at this
    omega
  have hR : 2 ≤ (halfSupport true sc.1).card := by
    have := Matching.halfFeature_size sc hsc true
    change 3≤(halfSupport true sc.1).card at this
    omega
  change _ = (rp p : ℂ) * ip
    (featAdj μ 𝒮₆ g (supportFeature (halfSupport false sc.1)))
    (featAdj μ 𝒮₆ f (supportFeature (halfSupport true sc.1))) + _
  rw [supportFeature_star _ hL, supportFeature_star _ hR]
  exact tracePair_scaled_factor μ 𝒮₆
    ⟨halfSupport false sc.1, mem_filter.mpr ⟨mem_univ _, hL⟩⟩
    ⟨halfSupport true sc.1, mem_filter.mpr ⟨mem_univ _, hR⟩⟩ g f

noncomputable def variableForm (μ : (Fin 6 → ZMod p) → ℝ)
    (g f : (Fin 6 → ZMod p) → ℂ) : ℂ :=
  (rp p : ℂ) * ∑ a, ∑ b, (layerCoeff a b : ℂ) *
    ip (featAdj μ 𝒮₆ g a) (featAdj μ 𝒮₆ f b)

noncomputable def meanForm (μ : (Fin 6 → ZMod p) → ℝ)
    (g f : (Fin 6 → ZMod p) → ℂ) : ℂ :=
  (rp p : ℂ)⁻¹ * (dictionary39.map fun sc => (sc.2 : ℂ) *
    conj (meanStarAdj μ (halfSupport false sc.1) g) *
      meanStarAdj μ (halfSupport true sc.1) f).sum

theorem score_factor (μ : (Fin 6 → ZMod p) → ℝ)
    (g f : (Fin 6 → ZMod p) → ℂ) :
    bil μ g (fun x y => rawScore x y) f =
      variableForm μ g f + meanForm μ g f := by
  rw [show (fun x y => rawScore x y) =
    (fun x y => (dictionary39.map fun sc => (sc.2 : ℝ) * (rp p)⁻¹ *
      tracePair (halfSupport false sc.1) (halfSupport true sc.1) x y).sum)
    from funext fun x => funext fun y => raw_score x y]
  rw [bil_list_sum]
  have he : (dictionary39.map fun sc => bil μ g (fun x y =>
      (sc.2 : ℝ) * (rp p)⁻¹ *
        tracePair (halfSupport false sc.1) (halfSupport true sc.1) x y) f).sum =
      (dictionary39.map fun sc =>
        (rp p : ℂ) * ((sc.2 : ℂ) * ip (featAdj μ 𝒮₆ g (auxFeature false sc.1))
          (featAdj μ 𝒮₆ f (auxFeature true sc.1))) +
        (rp p : ℂ)⁻¹ * ((sc.2 : ℂ) * conj (meanStarAdj μ (halfSupport false sc.1) g) *
          meanStarAdj μ (halfSupport true sc.1) f)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro sc hsc
    rw [show (fun x y => (sc.2 : ℝ) * (rp p)⁻¹ *
      tracePair (halfSupport false sc.1) (halfSupport true sc.1) x y) =
      (fun x y => (sc.2 : ℝ) * ((rp p)⁻¹ *
        tracePair (halfSupport false sc.1) (halfSupport true sc.1) x y))
      from funext fun x => funext fun y => mul_assoc _ _ _]
    rw [bil_smul, trace_factor μ sc hsc]
    push_cast
    ring
  rw [he, List.sum_map_add, List.sum_map_mul_left, List.sum_map_mul_left]
  unfold variableForm meanForm
  rw [layerCoeff_eval]

theorem variableForm_center (μ : (Fin 6 → ZMod p) → ℝ) (hμ1 : ∑ x, μ x = 1)
    (hinv : ∀ s c x, s ≠ 0 → IsSquare s → μ (affLab s c x) = μ x)
    (g f : (Fin 6 → ZMod p) → ℂ) :
    variableForm μ (cent μ g) (cent μ f) = variableForm μ g f := by
  unfold variableForm
  rw [featAdj_cent μ hμ1 hinv g, featAdj_cent μ hμ1 hinv f]

noncomputable def unscaledLeading (t : ℝ) (x y : Fin 6 → ZMod p) : ℝ :=
  softStarPart sign21 x y + CoherentParameters.strength t *
    rawScore x y

theorem leading_identity (hp2 : p ≠ 2) (hp3 : p % 4 = 3)
    (μ : (Fin 6 → ZMod p) → ℝ) (hμ1 : ∑ x, μ x = 1)
    (hinv : ∀ s c x, s ≠ 0 → IsSquare s → μ (affLab s c x) = μ x)
    (t : ℝ) (f : (Fin 6 → ZMod p) → ℂ) :
    bil μ (cent μ f) (unscaledLeading t) (cent μ f) =
      leadingForm .layer t μ f + (CoherentParameters.strength t : ℂ) *
        meanForm μ (cent μ f) (cent μ f) := by
  unfold unscaledLeading
  rw [bil_add, bil_smul, score_factor, variableForm_center μ hμ1 hinv,
    softStar_factor hp2 hp3 μ hμ1 hinv]
  unfold leadingForm variableForm
  rw [leading_block]
  ring

end Sarkozy.RecordInduction.MiddleRoot.CoherentLayer.Frame
