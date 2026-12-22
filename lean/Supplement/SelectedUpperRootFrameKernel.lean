module

public import Supplement.SelectedUpperRootFrameCoefficient
public import Supplement.SelectedUpperRootFrameSynthesis

/-! Identification of the finite star matrix with the original, physical
quadratic-character expansion of the LL20 and LL22 root cuts. -/
@[expose] public section

namespace Sarkozy.RecordInduction.UpperPrime.RootFrame

open Finset Sarkozy.SpectralC Sarkozy.SpectralD Sarkozy.SpectralD.StarMatrix
open scoped BigOperators
variable (c : Cut) {p : ℕ} [Fact p.Prime]

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

section Supports
variable {U : Type*} [DecidableEq U] (N : Finset U) (C : Finset (Finset U))
  (hin : ∀ S, S ⊆ N → 2 ≤ S.card → S ∈ C)
  (hlarge : ∀ S ∈ C, 2 ≤ S.card)

include hlarge hin in
private theorem two_sets : N.powerset.filter (fun S => 2 ≤ S.card) =
    C.filter (fun S => S ⊆ N) := by
  ext S
  simp only [mem_filter,mem_powerset]
  exact ⟨fun ⟨hs,hc⟩ => ⟨hin _ hs hc,hs⟩,fun ⟨hS,hs⟩ => ⟨hs,hlarge _ hS⟩⟩

include hlarge hin in
private theorem nonempty_sets : N.powerset.filter (fun S => S.Nonempty) =
    (N.image (fun i => {i})) ∪ C.filter (fun S => S ⊆ N) := by
  ext S
  simp only [mem_filter,mem_powerset,mem_union,mem_image]
  constructor
  · rintro ⟨hs,hne⟩
    by_cases h2 : 2 ≤ S.card
    · exact Or.inr ⟨hin _ hs h2,hs⟩
    · have hpos := card_pos.mpr hne
      obtain ⟨i,hi⟩ := card_eq_one.mp (show S.card=1 by omega)
      exact Or.inl ⟨i,hs (hi ▸ mem_singleton_self i),hi.symm⟩
  · rintro (⟨i,hi,rfl⟩|⟨hS,hs⟩)
    · exact ⟨singleton_subset_iff.mpr hi,singleton_nonempty _⟩
    · exact ⟨hs,card_pos.mp ((by decide : 0 < 2).trans_le (hlarge _ hS))⟩

include hlarge in
private theorem single_disjoint :
    Disjoint (N.image (fun i => {i})) (C.filter (fun S => S ⊆ N)) := by
  apply disjoint_left.mpr
  intro S hS hP
  obtain ⟨i,_,rfl⟩ := mem_image.mp hS
  have hc := hlarge _ (mem_filter.mp hP).1
  simp at hc
include hlarge hin in
private theorem sum_columns [Fintype U] (a : U → ℝ) (f : Finset U → ℝ)
    (hone : ∀ i, f {i}=a i) (hoff : ∀ i, i ∉ N → a i=0) :
    ∑ S ∈ N.powerset.filter (fun S => S.Nonempty),f S =
      (∑ i,a i) + ∑ S ∈ C,if S ⊆ N then f S else 0 := by
  rw [nonempty_sets N C hin hlarge,sum_union (single_disjoint N C hlarge),sum_image (fun _ _ _ _ h => singleton_inj.mp h),sum_filter]
  apply congrArg₂ (·+·) _ rfl
  simp_rw [hone]
  exact sum_subset (subset_univ _) (fun i _ hi => hoff i hi)

include hlarge hin in
private theorem sum_rows (f : Finset U → ℝ) :
    ∑ S ∈ N.powerset.filter (fun S => 2 ≤ S.card),f S =
      ∑ S ∈ C,if S ⊆ N then f S else 0 := by rw [two_sets N C hin hlarge,sum_filter]

end Supports

private theorem pair_of_subset (j : (Site c)) (S : Finset (Site c)) (hs : S ⊆ (physical c).Nset j) (hc : 2 ≤ S.card) : S ∈ (pairs c) :=
  mem_filter.mpr ⟨mem_biUnion.mpr ⟨j,mem_univ _,mem_powerset.mpr hs⟩,hc⟩

private theorem large_pair (S : Finset (Site c)) (h : S ∈ (pairs c)) : 2 ≤ S.card := (pair_size c ⟨S,h⟩).1

private theorem column (j : (Site c)) (S : Finset (Site c)) (x y : (Site c) → ZMod p) :
    Spectral.colChar (physical c) j S x y = (∏ i ∈ S, sign c p i j) * ∏ i ∈ S, chiRe (y j-x i) := by
  unfold Spectral.colChar sign chiRe
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun i _ => by rw [map_mul]; push_cast; rfl

private theorem row (i : (Site c)) (S : Finset (Site c)) (x y : (Site c) → ZMod p) :
    Spectral.rowChar (physical c) i S x y = (∏ j ∈ S, sign c p i j) * ∏ j ∈ S, chiRe (y j-x i) := by
  unfold Spectral.rowChar sign chiRe
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun j _ => by rw [map_mul]; push_cast; rfl

private theorem cols (j : (Site c)) (x y : (Site c) → ZMod p) :
    ∑ S ∈ ((physical c).Nset j).powerset.filter (fun S => S.Nonempty), Spectral.colChar (physical c) j S x y =
      (∑ i, sign c p i j * chiRe (y j-x i)) +
      ∑ S ∈ (pairs c), right c p S j * ∏ i ∈ S, chiRe (y j-x i) := by
  apply (sum_columns ((physical c).Nset j) (pairs c) (pair_of_subset c j) (large_pair c) (fun i => sign c p i j*chiRe (y j-x i))
    (fun S => Spectral.colChar (physical c) j S x y) (fun i => by simpa only [prod_singleton] using column c j {i} x y)
    (fun i hi => by rw [sign_zero c p hi,zero_mul])).trans
  apply congrArg₂ (·+·) rfl
  apply sum_congr rfl
  intro S _
  by_cases h : S ⊆ (physical c).Nset j
  · simpa only [right,h,↓reduceIte] using column c j S x y
  · simp [right,h]

private theorem rows (i : (Site c)) (x y : (Site c) → ZMod p) :
    ∑ S ∈ ((physical c).Nset i).powerset.filter (fun S => 2 ≤ S.card), Spectral.rowChar (physical c) i S x y =
      ∑ S ∈ (pairs c), left c p i S * ∏ j ∈ S, chiRe (y j-x i) := by
  apply (sum_rows ((physical c).Nset i) (pairs c) (pair_of_subset c i) (large_pair c) (fun S => Spectral.rowChar (physical c) i S x y)).trans
  apply sum_congr rfl
  intro S _
  by_cases h : S ⊆ (physical c).Nset i
  · simpa only [left,h,↓reduceIte] using row c i S x y
  · simp [left,h]

theorem star_kernel (x y : (Site c) → ZMod p) :
    Spectral.starKer (physical c) x y = starPart (sign c p) (left c p) (right c p) (pairs c) x y := by
  unfold Spectral.starKer starPart
  rw [sum_congr rfl (fun j _ => cols c j x y),sum_congr rfl (fun j _ => rows c j x y)]
  rw [sum_add_distrib]
  have h1 := sum_comm (s:=univ) (t:=univ) (f:= fun j i : (Site c) => sign c p i j * chiRe (y j-x i))
  have h2 := sum_comm (s:=univ) (t:=(pairs c)) (f:= fun j S =>
    right c p S j * ∏ i ∈ S, chiRe (y j-x i))
  rw [h1,h2]
  ring

theorem star_bilinear (hp : 2^46 ≤ p) (hp3 : p%4=3) (hW : Labellings.WeilBound (ZMod p))
    (hne : (Labellings.injLabellings (ZMod p) (physical c).G).Nonempty)
    (g f : ((Site c) → ZMod p) → ℂ) :
    ‖bil ((physical c).halfLaw hne).weight (cent ((physical c).halfLaw hne).weight g) (Spectral.starKer (physical c))
      (cent ((physical c).halfLaw hne).weight f)‖ ≤
      rp p * (rawPrice c:ℝ) * (1+(featurePrice:ℝ)*rp p) *
      √(∑ x, ((physical c).halfLaw hne).weight x * ‖g x‖^2) *
      √(∑ x, ((physical c).halfLaw hne).weight x * ‖f x‖^2) := by
  have hker : Spectral.starKer (p:=p) (physical c) = starPart (sign c p) (left c p) (right c p) (pairs c) :=
    funext fun x => funext fun y => star_kernel c x y
  rw [hker]
  obtain ⟨h0,h1,hinv,_⟩ := graphWeight_hyps (physical c).halfGraph ((physical c).half_nonempty hne)
  have hr : 0 ≤ rp p := by unfold rp; positivity
  apply starPart_norm_le (by omega) hp3 _ h0 h1 hinv _ _ _ _ ((Rat.cast_nonneg (K:=ℝ)).mpr (raw_nonneg c)) (by positivity)
    (matrix_form_bound c p hp3) _ g f
  intro h hh
  simp only [featKer_eq_features]
  exact synthesis c hp hp3 hW hne h hh

end Sarkozy.RecordInduction.UpperPrime.RootFrame
