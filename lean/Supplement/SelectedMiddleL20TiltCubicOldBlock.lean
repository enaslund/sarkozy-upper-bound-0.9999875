module

public import Supplement.SelectedMiddleL20TiltActiveCubic

/-! Restricting the complete old star operator to its eighteen nonzero coordinates.
Both the real entries and the skew component multiplying the Legendre transform
vanish off these rows and columns. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.LinearChamber.ActiveFrame
open Finset Sarkozy.L20Cap Sarkozy.SpectralC Sarkozy.SpectralD Sarkozy.PositiveRoots
open StarMatrix
local notation "𝒮₆" => supports (Fin 6)

private def active := (univ : Finset Both).image index

private theorem outside : ∀ i : Idx, i∉active →
    ∃ S : {S : Finset (Fin 6) // S∈𝒮₆}, S.val∉twelve ∧ i=.inr S := by decide +kernel

private theorem restrict_sum (f : Idx→ℂ) (zero : ∀ i, i∉active → f i=0) :
    (∑ i,f i)=∑ a : Both,f (index a) := by
  classical
  calc
    _ = ∑ i∈active,f i := (sum_subset (subset_univ _) (fun i _ hi => zero i hi)).symm
    _ = _ := sum_image (fun _ _ _ _ e=>embedding.injective e)

private theorem re_entry (i j : Idx) : (softM D20 i j).re=starM0 (softL D20) (softR D20) 𝒮₆ i j := by
  simp [softM,matI]
private theorem im_entry (i j : Idx) : (softM D20 i j).im=starM1 D20 𝒮₆ i j := by
  simp [softM,matI]

theorem old_block {p : ℕ} [Fact p.Prime] (u : Idx→ZMod p→ℂ) :
    blockForm (starM0 (softL D20) (softR D20) 𝒮₆) (starM1 D20 𝒮₆) u u=
    blockForm (realMatrix 0) (imagMatrix 0) (fun a=>u (index a)) (fun a=>u (index a)) := by
  let term (i j : Idx) := ip (u i) (fun t=>
    ((softM D20 i j).re:ℂ)*u j t+((softM D20 i j).im:ℂ)*phiHat (u j) t)
  have vanish (i j) (h : softM D20 i j=0) : term i j=0 := by simp [term,h,ip]
  have zrow (i j) (hi : i∉active) : term i j=0 := by
    obtain ⟨s,hs,rfl⟩ := outside i hi
    exact vanish _ _ (softM_D20_inactive s hs j).1
  have zcol (i j) (hj : j∉active) : term i j=0 := by
    obtain ⟨s,hs,rfl⟩ := outside j hj
    exact vanish _ _ (softM_D20_inactive s hs i).2
  have e : ∀ a b : Both, realMatrix 0 a b=(softM D20 (index a) (index b)).re ∧
      imagMatrix 0 a b=(softM D20 (index a) (index b)).im := by
    intro a b; simp [realMatrix,imagMatrix,Mlam]
  unfold blockForm
  simp only [←re_entry,←im_entry,(e _ _).1,(e _ _).2]
  change (∑ i,∑ j,term i j)=∑ a : Both,∑ b : Both,term (index a) (index b)
  rw [restrict_sum (fun i=>∑ j,term i j) (fun i hi=>sum_eq_zero (fun j _ => zrow i j hi))]
  exact sum_congr rfl (fun _ _=>restrict_sum _ (zcol _))

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.LinearChamber.ActiveFrame
