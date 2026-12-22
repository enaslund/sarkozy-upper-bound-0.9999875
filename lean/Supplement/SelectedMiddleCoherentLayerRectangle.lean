module

public import Supplement.SelectedMiddleCoherentLayerTriangleTransport
public import Supplement.SelectedMiddleCoherentLayerTriangleRows
public import Sarkozy.PositiveRoots.CoherentRectangle

/-! Crossed shared-label Gram multipliers on the twelve-edge physical layer
product. Each covariance norm costs 65 for the triangle square row and 65 for
changing to the actual half law. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.CoherentLayer
open Finset Sarkozy.Labellings Sarkozy.Cuts Sarkozy.Recentering Sarkozy.SpectralD
open Sarkozy.PositiveRoots.CoherentFrame

variable {p : ℕ} [Fact p.Prime]
variable {Ω : Type*} [Fintype Ω]

theorem kernelForm_support {X : Type*} [Fintype X] (μ : FiniteLaw X) (K L : X→X→ℝ)
    (he : ∀ x y,μ.weight x≠0 → μ.weight y≠0 → K x y=L x y) (f g) :
    kernelForm μ μ K f g=kernelForm μ μ L f g := by
  simp only [kernelForm,LinearMap.mk₂_apply]
  apply sum_congr rfl;intro x _
  apply sum_congr rfl;intro y _
  by_cases hx : μ.weight x=0
  · simp [hx]
  by_cases hy : μ.weight y=0
  · simp [hy]
  rw [he x y hx hy]

theorem crossed_product (b : Bool) (x y : L21.Half→ZMod p) (hx : Function.Injective x) (hy : Function.Injective y) :
    Cx.prodKer L21.cut x y =
    injectiveTriangle (triangleChart b x).1 (triangleChart (!b) y).2 *
      injectiveTriangle (triangleChart (!b) y).1 (triangleChart b x).2 := by
  change _=injectiveTriangle (restrictTriangle b x) (restrictTriangle (!(!b)) y) *
    injectiveTriangle (restrictTriangle (!b) y) (restrictTriangle (!b) x)
  rw [Bool.not_not]
  simp only [injectiveTriangle,restrictTriangle_inj _ _ hx,restrictTriangle_inj _ _ hy,true_and,ite_true]
  rw [triangle_symmetric (restrictTriangle (!b) y),triangle_product]
  cases b with
  | false => rfl
  | true => exact mul_comm _ _

theorem physical_crossed_gram (hp : 2^45≤p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (hn : (injLabellings (ZMod p) L21.cut.G).Nonempty) (b : Bool) (π : FiniteLaw Ω)
    (φ φ' ψ ψ' : Triple p→Ω→ℝ) (hψ : ∀ y z,|ψ y z|≤1) (hψ' : ∀ y z,|ψ' y z|≤1)
    {a a' : ℝ} (ha : 0≤a) (ha' : 0≤a')
    (A : ∀ f, kernelForm (triLaw p) (triLaw p) (fun x y=>ip π (φ x) (φ y)) f f≤a^2*nrm (triLaw p) f^2)
    (A' : ∀ f, kernelForm (triLaw p) (triLaw p) (fun x y=>ip π (φ' x) (φ' y)) f f≤a'^2*nrm (triLaw p) f^2)
    (f g) :
    let μ := L21.cut.halfLaw hn
    |kernelForm μ μ (fun x y=>Cx.prodKer L21.cut x y*
      ip π (fun z=>φ (restrictTriangle b x) z*ψ (restrictTriangle (!b) x) z)
        (fun z=>φ' (restrictTriangle (!b) y) z*ψ' (restrictTriangle b y) z)) f g|
      ≤ (4225*a*a')*nrm μ f*nrm μ g := by
  intro μ
  let K := fun (x y : Triple p × Triple p) =>
    injectiveTriangle x.1 y.2 * injectiveTriangle y.1 x.2 *
      ip π (fun z=>φ x.1 z*ψ x.2 z) (fun z=>φ' y.1 z*ψ' y.2 z)
  have D := decorated_rectangle_norm (triLaw p) (fun _=>inv_pos.mpr (by exact_mod_cast Fintype.card_pos))
    (triLaw p) π injectiveTriangle φ φ' ψ ψ' hψ hψ' (by norm_num : (0:ℝ)≤65) ha ha'
    (triangle_row_square h3 hp) A A'
  have h := triangle_transport hp w hn b (!b) K (show 0≤65*a*a' by positivity) D f g
  have e : kernelForm μ μ (fun x y=>Cx.prodKer L21.cut x y*
      ip π (fun z=>φ (restrictTriangle b x) z*ψ (restrictTriangle (!b) x) z)
        (fun z=>φ' (restrictTriangle (!b) y) z*ψ' (restrictTriangle b y) z)) f g =
      kernelForm μ μ (fun x y => K (triangleChart b x) (triangleChart (!b) y)) f g := by
    apply kernelForm_support; intro x y hx hy
    rw [crossed_product b x y (Spectral.injective_of_halfLaw_ne_zero L21.cut hn hx)
      (Spectral.injective_of_halfLaw_ne_zero L21.cut hn hy)]
    cases b <;> rfl
  rw [e]
  exact h.trans_eq (by ring)

end Sarkozy.RecordInduction.MiddleRoot.CoherentLayer
