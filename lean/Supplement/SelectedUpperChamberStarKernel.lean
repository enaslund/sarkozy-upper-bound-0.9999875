module

public import Supplement.SelectedUpperChamberPhysicalMatrix
public import Supplement.SelectedUpperChamberStars

/-! Identification of the finite star matrix with the original, physical
quadratic-character expansion of each chamber cut. -/
@[expose] public section

namespace Sarkozy.RecordInduction.UpperPrime.Chamber.Frame

open Finset Sarkozy.SpectralC Sarkozy.SpectralD Sarkozy.SpectralD.StarMatrix
open scoped BigOperators
variable (c : Kind) {p : ℕ} [Fact p.Prime]

set_option synthInstance.maxSize 8192
set_option maxRecDepth 10000

private theorem two_sets : ∀ j : Site, ((nb c) j).powerset.filter (fun S => 2 ≤ S.card) =
    (pairs c).filter (fun S => S ⊆ (nb c) j) := by cases c <;> decide +kernel

private theorem nonempty_sets : ∀ j : Site, ((nb c) j).powerset.filter (fun S => S.Nonempty) =
    (((nb c) j).image (fun i => {i})) ∪ (pairs c).filter (fun S => S ⊆ (nb c) j) := by cases c <;> decide +kernel

private theorem single_disjoint : ∀ j : Site,
    Disjoint (((nb c) j).image (fun i => {i})) ((pairs c).filter (fun S => S ⊆ (nb c) j)) := by cases c <;> decide +kernel

private theorem column (j : Site) (S : Finset Site) (x y : Site → ZMod p) :
    Spectral.colChar (data c) j S x y = (∏ i ∈ S, (sign c) p i j) * ∏ i ∈ S, chiRe (y j-x i) := by
  unfold Spectral.colChar sign chiRe
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun i _ => by rw [map_mul]; push_cast; rfl

private theorem row (i : Site) (S : Finset Site) (x y : Site → ZMod p) :
    Spectral.rowChar (data c) i S x y = (∏ j ∈ S, (sign c) p i j) * ∏ j ∈ S, chiRe (y j-x i) := by
  unfold Spectral.rowChar sign chiRe
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun j _ => by rw [map_mul]; push_cast; rfl

private theorem cols (j : Site) (x y : Site → ZMod p) :
    ∑ S ∈ ((data c).Nset j).powerset.filter (fun S => S.Nonempty), Spectral.colChar (data c) j S x y =
      (∑ i, (sign c) p i j * chiRe (y j-x i)) +
      ∑ S ∈ (pairs c), (right c) p S j * ∏ i ∈ S, chiRe (y j-x i) := by
  rw [(neighbors c),(nonempty_sets c),sum_union ((single_disjoint c) _),sum_image (fun _ _ _ _ h => singleton_inj.mp h)]
  congr 1
  · trans ∑ i ∈ (nb c) j, (sign c) p i j * chiRe (y j-x i)
    · apply sum_congr rfl
      intro i _
      simpa only [prod_singleton] using (column c) j {i} x y
    apply sum_subset (subset_univ _)
    intro i _ hi
    rw [(sign_zero c) p hi,zero_mul]
  · rw [sum_filter]
    apply sum_congr rfl
    intro S _
    by_cases h : S ⊆ (nb c) j
    · simpa only [right,h,↓reduceIte] using (column c) j S x y
    · simp [right,h]

private theorem rows (i : Site) (x y : Site → ZMod p) :
    ∑ S ∈ ((data c).Nset i).powerset.filter (fun S => 2 ≤ S.card), Spectral.rowChar (data c) i S x y =
      ∑ S ∈ (pairs c), (left c) p i S * ∏ j ∈ S, chiRe (y j-x i) := by
  rw [(neighbors c),(two_sets c),sum_filter]
  apply sum_congr rfl
  intro S _
  by_cases h : S ⊆ (nb c) i
  · simpa only [left,h,↓reduceIte] using (row c) i S x y
  · simp [left,h]

theorem star_kernel (x y : Site → ZMod p) :
    Spectral.starKer (data c) x y = starPart ((sign c) p) ((left c) p) ((right c) p) (pairs c) x y := by
  unfold Spectral.starKer starPart
  rw [sum_congr rfl (fun j _ => (cols c) j x y),sum_congr rfl (fun j _ => (rows c) j x y)]
  rw [sum_add_distrib]
  have h1 := sum_comm (s:=univ) (t:=univ) (f:= fun j i : Site => (sign c) p i j * chiRe (y j-x i))
  have h2 := sum_comm (s:=univ) (t:=(pairs c)) (f:= fun j S =>
    (right c) p S j * ∏ i ∈ S, chiRe (y j-x i))
  rw [h1,h2]
  ring

theorem star_bilinear (hp : 2^46 ≤ p) (hp3 : p%4=3) (hW : Labellings.WeilBound (ZMod p))
    (hne : (Labellings.injLabellings (ZMod p) (data c).G).Nonempty)
    (g f : (Site → ZMod p) → ℂ) :
    ‖bil ((data c).halfLaw hne).weight (cent ((data c).halfLaw hne).weight g) (Spectral.starKer (data c))
      (cent ((data c).halfLaw hne).weight f)‖ ≤
      rp p * (rawPrice c:ℝ) * (1+(featurePrice c:ℝ)*rp p) *
      √(∑ x, ((data c).halfLaw hne).weight x * ‖g x‖^2) *
      √(∑ x, ((data c).halfLaw hne).weight x * ‖f x‖^2) := by
  have hker : Spectral.starKer (p:=p) (data c) = starPart ((sign c) p) ((left c) p) ((right c) p) (pairs c) :=
    funext fun x => funext fun y => (star_kernel c) x y
  rw [hker]
  obtain ⟨h0,h1,hinv,_⟩ := graphWeight_hyps (data c).halfGraph ((data c).half_nonempty hne)
  have hr : 0 ≤ rp p := by unfold rp; positivity
  apply starPart_norm_le (by omega) hp3 _ h0 h1 hinv _ _ _ _ ((Rat.cast_nonneg (K:=ℝ)).mpr (rawPrice_nonneg c)) (by positivity)
    ((matrix_norm c) p hp3) _ g f
  intro h hh
  simp only [featKer_eq_features]
  exact (synthesis c) hp hp3 hW hne h hh

end Sarkozy.RecordInduction.UpperPrime.Chamber.Frame
