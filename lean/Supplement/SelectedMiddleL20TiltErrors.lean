module

public import Supplement.SelectedMiddleL20TiltCollision

/-! Physical raw square error and linear collision cost for every selected
individual-square chamber. The core-pair spike bound here uses the uniform
256 pointwise rectangle cap, so its price is stated explicitly. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted
open Finset Sarkozy.L20Cap Sarkozy.Cuts Sarkozy.Labellings Sarkozy.PositiveRoots Sarkozy.Recentering

variable {p : ℕ} [Fact p.Prime] [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

theorem average {X : Type*} [Fintype X] (μ : FiniteLaw X) (K : Fin 3 → X→X→ℝ) (c : ℝ)
    (f g : X→ℝ) (h : ∀ j, |kernelForm μ μ (K j) f g| ≤ c*nrm μ f*nrm μ g) :
    |kernelForm μ μ (fun x y => (1/3:ℝ)*∑ j,K j x y) f g| ≤ c*nrm μ f*nrm μ g := by
  rw [kernelForm_smul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤1/3)]
  simp only [Fin.sum_univ_three,Layer.kernelForm_add_kernel]
  have H := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (h 0) (h 1))) (h 2))
  linarith only [H]

theorem linear_collision (hp : 64≤p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (h6 : 6≤Fintype.card (ZMod p)) (f g : Full p→ℝ) :
    |kernelForm (halfLaw h6) (halfLaw h6) (fun x y => collK x y*etaBar score x y) f g| ≤
      deletionPrice p (2+1/Real.sqrt p) (Real.sqrt p) * nrm (halfLaw h6) f * nrm (halfLaw h6) g := by
  let W (j : Fin 3) (x y : Full p) := collK x y * score j x y
  have eq : (fun x y : Full p => collK x y*etaBar score x y) = fun x y => (1/3:ℝ)*∑ j,W j x y := by
    funext x y; unfold etaBar W; rw [←mul_sum]; ring
  rw [eq]
  exact average _ W _ f g (fun j => score_deletion id _ _ (by positivity) (by positivity) h3 hp w h6
    (fun k x y => abs_score_ordinary k x y h3 w) abs_score_spike j f g)

theorem square_collision (hp : 64≤p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (h6 : 6≤Fintype.card (ZMod p)) (f g : Full p→ℝ) :
    |kernelForm (halfLaw h6) (halfLaw h6) (fun x y => collK x y*(sqMean score x y-1)) f g| ≤
      deletionPrice p ((2+1/Real.sqrt p)^2-1) p * nrm (halfLaw h6) f * nrm (halfLaw h6) g := by
  let W (j : Fin 3) (x y : Full p) := collK x y*(score j x y^2-1)
  have eq : (fun x y : Full p => collK x y*(sqMean score x y-1)) = fun x y => (1/3:ℝ)*∑ j,W j x y := by
    funext x y; simp only [W,sqMean,Fin.sum_univ_three]; ring
  rw [eq]
  let b := 2+1/Real.sqrt (p:ℝ)
  have b2 : 2≤b := le_add_of_nonneg_right (by positivity)
  have C : 0≤b^2-1 := by nlinarith only [b2,sq_nonneg (b-2)]
  have ho (j : Fin 3) (x y : Full p) (h : ¬spike j x y) : |score j x y^2-1|≤b^2-1 := by
    have B := pow_le_pow_left₀ (abs_nonneg _) (abs_score_ordinary j x y h3 w h) 2
    rw [sq_abs] at B; change _≤b^2 at B
    apply abs_le.mpr
    constructor <;> nlinarith only [B,b2,sq_nonneg (score j x y),sq_nonneg (b-2)]
  have hs (j : Fin 3) (x y : Full p) (h : spike j x y) : |score j x y^2-1|≤(p:ℝ) := by
    have B := pow_le_pow_left₀ (abs_nonneg _) (abs_score_spike j x y h) 2
    rw [sq_abs,Real.sq_sqrt (Nat.cast_nonneg _)] at B
    have hpR : (1:ℝ)≤p := by exact_mod_cast (show 1≤p by omega)
    exact abs_le.mpr ⟨by linarith only [hpR,sq_nonneg (score j x y)],by linarith only [B]⟩
  exact average _ W _ f g (fun j => score_deletion (fun t => t^2-1) _ _ C (Nat.cast_nonneg p)
    h3 hp w h6 ho hs j f g)

noncomputable def squareError (p : ℕ) [Fact p.Prime] [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))] :=
  1040/(p:ℝ) + deletionPrice p ((2+1/Real.sqrt p)^2-1) p

/-- The square hypothesis of the chamber proposition now has a proved raw cost on
the actual injective chamber half, including all deleted coincidences. -/
theorem raw_square (hp : 2^24≤p) (h3 : p%4=3) (w : Target.Weil) (ao : Target.AhlgrenOno)
    (four : Target.FourCycle) (h6 : 6≤Fintype.card (ZMod p)) (f g : Full p→ℝ) :
    |kernelForm (halfLaw h6) (halfLaw h6) (fun x y => K0 x y * sqMean score x y - K0 x y) f g| ≤
      squareError p*nrm (halfLaw h6) f*nrm (halfLaw h6) g := by
  let μ := halfLaw h6
  let A (x y : Full p) := Ksoft x y*sqMean score x y - Ksoft x y
  let B (x y : Full p) := collK x y*(sqMean score x y-1)
  have E : kernelForm μ μ (fun x y => K0 x y*sqMean score x y-K0 x y) f g =
      kernelForm μ μ A f g - kernelForm μ μ B f g := by
    simp only [kernelForm,LinearMap.mk₂_apply,←sum_sub_distrib]
    apply sum_congr rfl; intro x _
    apply sum_congr rfl; intro y _
    rw [K0_eq]; dsimp only [A,B]; ring
  rw [E]
  have h₁ := soft_square hp h3 w ao four h6 f g
  have h₂ := square_collision (by omega) h3 (weilBound_of_target w p (by omega)) h6 f g
  exact ((abs_sub _ _).trans (add_le_add h₁ h₂)).trans_eq (by unfold squareError; ring)

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted
