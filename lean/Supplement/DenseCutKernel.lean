module

public import Sarkozy.PartVRecords.DenseComparison
public import Sarkozy.SpectralD.CxExpansion
public import Sarkozy.SpectralD.StarMatrix

/-! An unsoftened signed cross matrix in any numbering of the half sites
has exactly the same kernel as the original directed cut, up to its fixed
power of two. The identity includes the full cross-collision indicator. -/
@[expose] public section

namespace Sarkozy.Cuts

open Finset Sarkozy.SpectralC Sarkozy.SpectralD Sarkozy.SpectralD.StarMatrix Sarkozy.PartVRecords Sarkozy.Labellings

variable {p n : ℕ} [Fact p.Prime] {W : Type*} [Fintype W] [DecidableEq W]

private theorem sign_factor (D : SpecData W) (i j : D.cut.Half)
    (h3 : p%4=3) (v : ZMod p) : chiRe (Spectral.sgnF D i j*v)=(D.sgn i j:ℝ)*chiRe v := by
  have alt : D.sgn i j=1 ∨ D.sgn i j= -1 ∨ D.sgn i j=0 := by unfold SpecData.sgn; split_ifs <;> simp
  rcases alt with h|h|h
  · simp [Spectral.sgnF,h]
  · simp [Spectral.sgnF,h,chiRe_neg (by omega : p≠2) h3]
  · simp [Spectral.sgnF,h,chiRe]

theorem Hdense_eq_cutK (D : SpecData W) (e : Fin n ≃ D.cut.Half) (M : Fin n → Fin n → ℝ)
    (read : ∀ i j, M i j = (D.sgn (e i) (e j) : ℝ)) (h3 : p%4=3)
    (x y : D.cut.Half → ZMod p) :
    Hdense M (x ∘ e) (y ∘ e) = (2:ℝ)^D.mcross * D.cutK x y := by
  let a := fun t : D.cut.Half × D.cut.Half => 1+(D.sgn t.1 t.2:ℝ)*chiRe (y t.2-x t.1)
  have prodEq : Cx.prodKer D x y=∏ t,a t := by
    change (∏ t ∈ D.crossPairs,(1+chiRe (Spectral.sgnF D t.1 t.2*(y t.2-x t.1))))=_
    simp only [sign_factor D _ _ h3]
    exact prod_subset (subset_univ D.crossPairs) fun t _ hn => by
      have h : D.sgn t.1 t.2=0 := by simpa [SpecData.crossPairs] using hn
      simp [h]
  have prodRead : (∏ i,∏ j,(1+M i j*chiRe (y (e j)-x (e i))))=∏ t,a t := by
    rw [Fintype.prod_prod_type]
    simp only [read]
    calc _ = ∏ i,∏ j,a (e i,j) := prod_congr rfl fun i _ => e.prod_comp (fun j => a (e i,j))
         _ = _ := e.prod_comp (fun i => ∏ j,a (i,j))
  have dis : (∀ i j,x (e i)≠y (e j)) ↔ Disjoint (univ.image x) (univ.image y) := by
    rw [disjoint_left]
    constructor
    · rintro h v hx hy
      obtain ⟨u,_,rfl⟩ := mem_image.mp hx
      obtain ⟨t,_,eq⟩ := mem_image.mp hy
      exact h (e.symm u) (e.symm t) (by simpa using eq.symm)
    · intro h i j eq
      exact h (mem_image_of_mem x (mem_univ (e i))) (eq.symm ▸ mem_image_of_mem y (mem_univ (e j)))
  rw [SpecData.mcross,Cx.cutK_expansion D (by omega : p≠2)]
  change (if ∀ i j,x (e i)≠y (e j) then 1 else 0)*(∏ i,∏ j,(1+M i j*chiRe (y (e j)-x (e i))))=_
  rw [prodRead,←prodEq]
  by_cases h : Disjoint (univ.image x) (univ.image y)
  · simp only [dis,ite_eq_left h,one_mul,Cx.collKer,sub_zero]
  · simp only [dis,ite_eq_right h,zero_mul,Cx.collKer,sub_self]

/-- Reindexing the induced half law and using the original signs also identifies
the *normalized* pair on every joint test, including those testing just one marginal. -/
theorem Kdense_cut_expect (D : SpecData W) (hn : (injLabellings (ZMod p) D.G).Nonempty)
    (e : Fin n ≃ D.cut.Half) (M : Fin n → Fin n → ℝ) (μ : FiniteLaw (Fin n → ZMod p))
    (read : ∀ i j, M i j = (D.sgn (e i) (e j) : ℝ)) (h3 : p%4=3)
    (transport : ∀ f : (Fin n → ZMod p) → ℝ, (D.halfLaw hn).expect (fun x => f (x ∘ e)) = μ.expect f)
    (F : (Fin n → ZMod p) → (Fin n → ZMod p) → ℝ) :
    (graphLaw D.G hn).expect (fun y => F (D.halfL y ∘ e) (D.halfR y ∘ e)) =
    μ.expect (fun x => μ.expect (fun y => Kdense μ M x y * F x y)) := by
  let P := (D.halfLaw hn).product (D.halfLaw hn)
  have pair (f : (Fin n → ZMod p) → (Fin n → ZMod p) → ℝ) :
      P.expect (fun z => f (z.1 ∘ e) (z.2 ∘ e)) = μ.expect (fun x => μ.expect (f x)) := by
    rw [FiniteLaw.expect_product]
    simp only [transport]
    exact transport (fun x => μ.expect (f x))
  have mass : Zdense μ M = (2:ℝ)^D.mcross * D.cutZ hn := by
    have expectMass : Zdense μ M = μ.expect (fun x => μ.expect (Hdense M x)) := by
      simp only [Zdense, FiniteLaw.expect, mul_sum, mul_assoc]
    rw [expectMass, ←pair]
    simp only [Hdense_eq_cutK D e M read h3,FiniteLaw.expect_const_mul,SpecData.cutZ,P]
  let B := fun z : (D.cut.Half → ZMod p) × (D.cut.Half → ZMod p) => F (z.1 ∘ e) (z.2 ∘ e)
  have hh := D.expect_halves hn (fun x y => F (x ∘ e) (y ∘ e))
  change _ = P.expect (fun z => D.cutK z.1 z.2 * B z) / D.cutZ hn at hh
  rw [hh, ←pair]
  have scaled (z : (D.cut.Half → ZMod p) × (D.cut.Half → ZMod p)) :
      Kdense μ M (z.1 ∘ e) (z.2 ∘ e) * B z = (D.cutK z.1 z.2 * B z) * (D.cutZ hn)⁻¹ := by
    rw [Kdense,Hdense_eq_cutK D e M read h3,mass]
    field_simp
  change _ = P.expect (fun z => Kdense μ M (z.1 ∘ e) (z.2 ∘ e) * B z)
  rw [P.expect_congr scaled,FiniteLaw.expect_mul_const,div_eq_mul_inv]

end Sarkozy.Cuts
