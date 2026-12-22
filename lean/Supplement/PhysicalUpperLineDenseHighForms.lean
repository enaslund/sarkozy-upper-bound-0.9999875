module

public import Supplement.PhysicalUpperLineDenseHighCollision
public import Supplement.PhysicalUpperLineDenseHighRepair

/-! Subtracting one from the physical dense kernel gives a form bound
2^36/√p. Removing its complete star part improves the bound to 2^95/p. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge.High
open Sarkozy.Cuts
open Finset Sarkozy.Labellings Sarkozy.PartV Sarkozy.PartVRecords
open Sarkozy.SpectralC Sarkozy.SpectralD.StarMatrix Sarkozy.Recentering
open WeakExtraction
set_option exponentiation.threshold 2048
variable {X : Type*} [Fintype X]

noncomputable def form (μ : FiniteLaw X) (K : X → X → ℝ) (f g : X → ℝ) :=
  μ.expect (fun x => μ.expect (fun y => f x*K x y*g y))

theorem form_nested (μ : FiniteLaw X) (K : X → X → ℝ) (f g : X → ℝ) :
    form μ K f g = μ.expect (fun x => f x*μ.expect (fun y => K x y*g y)) := by
  simp only [form,mul_assoc,FiniteLaw.expect_const_mul]

theorem form_sub (μ : FiniteLaw X) (K L : X → X → ℝ) (f g : X → ℝ) :
    form μ (fun x y => K x y-L x y) f g = form μ K f g-form μ L f g := by
  simp only [form,mul_sub,sub_mul,FiniteLaw.expect_sub]

theorem sqrt_energy (μ : FiniteLaw X) (f : X → ℝ) : Real.sqrt (μ.expect (f · ^2))=nrm μ f := by
  rw [←nrm_sq_expect,Real.sqrt_sq (nrm_nonneg ..)]

variable {p : ℕ} [Fact p.Prime] {s : Bool}

omit [Fact p.Prime] in
theorem radius_small (high : 2^216≤p) : 0≤rp p ∧ rp p≤1/2^108 := by
  have hp : (2:ℝ)^216≤p := by exact_mod_cast high
  have h := Real.sqrt_le_sqrt hp
  rw [show 216=108*2 by rfl,pow_mul,Real.sqrt_sq (by positivity)] at h
  exact ⟨by unfold rp; positivity,by rw [rp,←one_div]; exact one_div_le_one_div_of_le (by positivity) h⟩

theorem kernel_bounds (high : 2^216≤p) (h3 : p%4=3) (w : WeilBound (ZMod p)) (h4 : Sarkozy.Extraction.FourCycleBound p)
    (hn : (injLabellings (ZMod p) (G s)).Nonempty) (D : Insertion.Coeff)
    (h : ∀ i j,|D i j|≤1) (supp : (occupied D).card≤78 ∧ ∀ e∈occupied D,signs e.1 e.2≠0)
    (f g : (I → ZMod p) → ℝ) :
    let μ := halfLaw hn
    let H := Insertion.channelH D
    let S := softStarPart (fun i j => (D i j:ℝ))
    |form μ (fun x y => H x y-1) f g|≤2^36*rp p*nrm μ f*nrm μ g ∧
    |form μ (fun x y => H x y-1-S x y) f g|≤2^95*(rp p)^2*nrm μ f*nrm μ g := by
  let μ := halfLaw hn
  let S := softStarPart (p:=p) (fun i j => (D i j:ℝ))
  let H := Insertion.channelH (p:=p) D
  let C := collisionPart (p:=p) D
  have H1 (x y : I → ZMod p) : H x y-1=S x y+(nonstar D x y-C x y) := by
    change Hdense _ x y-1=_
    rw [raw_expansion]; dsimp only [C,S]; ring
  have HS (x y : I → ZMod p) : H x y-1-S x y=nonstar D x y-C x y := by
    change Hdense _ x y-1-softStarPart _ x y=_
    rw [raw_expansion]; dsimp only [C]; ring
  have hp : 2^128≤p := le_trans (by decide) high
  have all := star_bound w hp h3 hn D h supp f g
  have ns := nonstar_bound w h4 hp h3 hn D h supp f g
  dsimp only at all ns
  simp only [sqrt_energy,←form_nested] at all ns
  have col := collision_form hn D h supp.1 f g
  change |form μ C f g|≤(324*2^78/p)*nrm μ f*nrm μ g at col
  have r := radius_small high
  have fee : (324*2^78:ℝ)/p ≤ 2^87*(rp p)^2 := by
    rw [Sarkozy.SpectralD.rp_sq,div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have c2 := col.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right fee (nrm_nonneg μ f)) (nrm_nonneg μ g))
  have residual : |form μ (fun x y=>nonstar D x y-C x y) f g|≤2^95*(rp p)^2*nrm μ f*nrm μ g := by
    rw [form_sub μ (nonstar D) C]
    apply (abs_sub _ _).trans ((add_le_add ns c2).trans _)
    dsimp only [μ,rp]
    have sign := mul_nonneg (mul_nonneg (sq_nonneg (Real.sqrt (p:ℝ))⁻¹) (nrm_nonneg (halfLaw hn) f)) (nrm_nonneg (halfLaw hn) g)
    linarith only [sign]
  have small : 2^95*(rp p)^2≤rp p := by
    have b := mul_le_mul_of_nonneg_right r.2 r.1
    nlinarith only [b,r.1]
  have cheap := residual.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right small (nrm_nonneg μ f)) (nrm_nonneg μ g))
  change |form μ (fun x y=>H x y-1) f g|≤_ ∧ |form μ (fun x y=>H x y-1-S x y) f g|≤_
  constructor
  · rw [show (fun x y=>H x y-1) = (fun x y => S x y+(nonstar D x y-C x y)) from funext (fun x=>funext (H1 x))]
    have add (K L : (I→ZMod p)→(I→ZMod p)→ℝ) : form μ (fun x y=>K x y+L x y) f g=form μ K f g+form μ L f g := by
      simp only [form,mul_add,add_mul,FiniteLaw.expect_add]
    rw [add S (fun x y=>nonstar D x y-C x y)]
    apply (abs_add_le ..).trans ((add_le_add all cheap).trans _)
    dsimp only [μ,rp]
    have sign := mul_nonneg (mul_nonneg (show 0≤(Real.sqrt (p:ℝ))⁻¹ from r.1) (nrm_nonneg (halfLaw hn) f)) (nrm_nonneg (halfLaw hn) g)
    linarith only [sign]
  · simpa only [HS] using residual

end Sarkozy.RecordInduction.UpperRepair.DenseMerge.High
