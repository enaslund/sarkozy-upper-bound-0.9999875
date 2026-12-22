module

public import Supplement.SelectedMiddleL20TiltCoreFibre
public import Supplement.SelectedMiddleL20TiltInterpolation

/-! The signed collision cost averages the separately bounded core and private
pair coincidences in their actual multiplicities, two core and one private. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted
open Finset Sarkozy.L20Cap Sarkozy.Cuts Sarkozy.Labellings Sarkozy.PositiveRoots Sarkozy.Recentering
open Protected.PrivatePin (fullLaw)

variable {p : ℕ} [Fact p.Prime] [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

noncomputable def fibre (p : ℕ) [Fact p.Prime] (j : Fin 3) : ℝ :=
  ![CoreFibre.price p,spikePrice p,CoreFibre.price p] j

theorem conditioned_fibre (j : Fin 3) (h3 : p%4=3) (hp : 7<p) (w : WeilBound (ZMod p))
    (h6 : 6≤Fintype.card (ZMod p)) (x : Full p) (hx : Avoid x) :
    (halfLaw h6).expect (fun y => if spike j x y then Ksoft x y else 0) ≤ fibre p j/prob (fullLaw p) Avoid := by
  unfold halfLaw
  rw [condLaw_expect,div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (hP_pos h6).le)
  let μ := fullLaw p
  have M := μ.expect_mono (fun y => show (if Avoid y then (1:ℝ) else 0)*(if spike j x y then Ksoft x y else 0)≤
      (if spike j x y then Ksoft x y else 0) from by
    by_cases hs : spike j x y <;> by_cases hy : Avoid y <;> simp [hs,hy,CoherentFrame.Ksoft_nonneg_actual h3])
  apply M.trans
  fin_cases j
  · exact CoreFibre.spike_row h3 hp w true x hx
  · exact spike_row 1 x h3 w
  · exact CoreFibre.spike_row h3 hp w false x hx

noncomputable def averagedFibre (p : ℕ) [Fact p.Prime] := (2*CoreFibre.price p+spikePrice p)/3

noncomputable def signedCollision (p : ℕ) [Fact p.Prime] [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]
    (a b : ℝ) := a*collisionPrice p+b*(averagedFibre p/prob (fullLaw p) Avoid)

theorem average_priced {X : Type*} [Fintype X] (μ : FiniteLaw X) (K : Fin 3→X→X→ℝ) (C : Fin 3→ℝ)
    (f g : X→ℝ) (h : ∀ j, |kernelForm μ μ (K j) f g| ≤ C j*nrm μ f*nrm μ g) :
    |kernelForm μ μ (fun x y => (1/3:ℝ)*∑ j,K j x y) f g| ≤
      ((C 0+C 1+C 2)/3)*nrm μ f*nrm μ g := by
  rw [kernelForm_smul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤1/3)]
  simp only [Fin.sum_univ_three,Layer.kernelForm_add_kernel]
  have H := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (h 0) (h 1))) (h 2))
  linarith only [H]

theorem residual_deletion_fibre (τ t : ℝ) (hτ : 0≤τ) (ht : 0≤t) (hp : 64≤p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (h6 : 6≤Fintype.card (ZMod p)) (f g : Full p→ℝ) :
    |kernelForm (halfLaw h6) (halfLaw h6) (fun x y => collK x y*residualWeight τ t x y) f g|≤
      signedCollision p (ordinary p τ t) (excess p t)*nrm (halfLaw h6) f*nrm (halfLaw h6) g := by
  let W (h : ℝ) := τ+2*t*h+t^2*h^2
  let K (j : Fin 3) (x y : Full p) := collK x y*W (score j x y)
  let s (j : Fin 3) := fibre p j/prob (fullLaw p) Avoid
  let a := ordinary p τ t
  let b := excess p t
  let C (j : Fin 3) := a*collisionPrice p+b*s j
  have E : (fun x y : Full p => collK x y*residualWeight τ t x y) = fun x y => (1/3:ℝ)*∑ j,K j x y := by
    funext x y; simp only [residualWeight,etaBar,sqMean,W,K,Fin.sum_univ_three]; ring
  rw [E]
  have hs (k : Fin 3) : s (Fin.rev k)=s k := by fin_cases k <;> rfl
  have H (j : Fin 3) := score_deletion_priced W a b
    (by unfold a ordinary; positivity) (by unfold b excess; positivity) h3 hp w h6 s hs
    (fun k x hx => conditioned_fibre k h3 (by omega) w h6 x hx)
    (fun k x y h => quadratic hτ ht (abs_score_ordinary k x y h3 w h)) (fun k x y h => by
      have he := quadratic hτ ht (abs_score_spike k x y h)
      rw [Real.sq_sqrt (Nat.cast_nonneg p)] at he
      apply he.trans
      unfold a b excess ordinary
      have h1 : 0≤2*t*(2+1/Real.sqrt p) := by positivity
      have h2 : 0≤t^2*(2+1/Real.sqrt p)^2 := by positivity
      linarith only [h1,h2]) j f g
  apply (average_priced _ K C f g H).trans_eq
  have e : (C 0+C 1+C 2)/3=signedCollision p a b := by
    change ((a*collisionPrice p+b*(CoreFibre.price p/prob (fullLaw p) Avoid))+
      (a*collisionPrice p+b*(spikePrice p/prob (fullLaw p) Avoid))+
      (a*collisionPrice p+b*(CoreFibre.price p/prob (fullLaw p) Avoid)))/3=_
    unfold signedCollision averagedFibre
    ring
  rw [e]

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted
