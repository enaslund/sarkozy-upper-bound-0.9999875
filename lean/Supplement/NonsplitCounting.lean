module

public import Supplement.NonsplitMultiplicity
public import Supplement.ProjectiveClassCounts

/-! The moved field elements enumerate the conjugate nonsplit tori. An upper
bound of two on the fibers suffices: the domain has exactly twice as many
elements as there are projectivities without a rational fixed point. -/

@[expose] public section

namespace Sarkozy.DLK

open Finset Sarkozy.Target
open scoped Classical

variable {p : ℕ} [hp : Fact p.Prime]
local notation "k" => ZMod p
local notation "K" => GaloisField p 2
local notation "Γ" => ProjectiveGroup p
local notation "U" => NormOneTorus (ZMod p) K
local notation "D" => MovingBasis p × NontrivialTorus p
noncomputable local instance countingGroupFintype : Fintype Γ := Fintype.ofFinite _
noncomputable local instance countingFieldFintype : Fintype K := Fintype.ofFinite _
attribute [local instance] torusFintype

theorem movingBasis_card : Fintype.card (MovingBasis p) = p * (p-1) := by
  classical
  let u := quadraticBasisElement p
  let e := quadraticCoordEquiv (quadratic_rank p) u.val u.property
  have hmove (z : k × k) : FiniteField.frobeniusAlgHom k K (e z) ≠ e z ↔ z.2 ≠ 0 := by
    change FiniteField.frobeniusAlgHom k K (algebraMap k K z.1 + algebraMap k K z.2 * u.val) ≠ _ ↔ _
    rw [map_add, map_mul, AlgHom.commutes, AlgHom.commutes]
    change _ + _ * _ ≠ algebraMap k K z.1 + algebraMap k K z.2 * u.val ↔ _
    rw [ne_eq, add_right_inj, mul_eq_mul_left_iff, not_or]
    constructor
    · exact fun h hz => h.2 (by rw [hz, map_zero])
    · exact fun hz => ⟨u.property, fun he => hz ((map_eq_zero _).mp he)⟩
  let f (z : k × kˣ) : MovingBasis p := ⟨e (z.1, z.2.val), (hmove _).mpr z.2.ne_zero⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      have he : (x.1,x.2.val) = (y.1,y.2.val) := e.injective (congrArg (fun z : MovingBasis p => z.val) h)
      exact Prod.ext (Prod.mk.inj he).1 (Units.ext (Prod.mk.inj he).2)
    · rintro ⟨a, ha⟩
      obtain ⟨z, rfl⟩ := e.surjective a
      exact ⟨(z.1, Units.mk0 _ ((hmove z).mp ha)), Subtype.ext rfl⟩
  rw [← Fintype.card_congr (Equiv.ofBijective f hf), Fintype.card_prod, Fintype.card_units, ZMod.card]

theorem nontrivialTorus_card : Fintype.card (NontrivialTorus p) = p := by
  change Fintype.card {s : U // ¬s = 1} = _
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, ← Nat.card_eq_fintype_card,
    normOneTorus_card (quadratic_rank p), ZMod.card]
  omega

noncomputable def fixedFree (p : ℕ) [Fact p.Prime] : Finset (ProjectiveGroup p) :=
  univ.filter fun g => fixedLines g.val = ∅

/-- Twice the number of fixed-point-free projectivities is `p²(p−1)`. -/
theorem two_mul_fixedFree_card :
    2 * (fixedFree p).card = p * (p-1) * p := by
  classical
  have hp2 := hp.out.two_le
  have hs : (p:ℂ)+1 ≠ 0 := by exact_mod_cast (by omega : p+1 ≠ 0)
  have h := Affine.sum_with_fixed_line (p := p) (fun _ => (1:ℂ)) (fun _ _ => rfl)
  rw [sum_boole, sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ _), card_univ,
    Fintype.card_units, ZMod.card] at h
  push_cast [Nat.cast_sub (by omega : 1 ≤ p-1), Nat.cast_sub (by omega : 1 ≤ p)] at h
  have hcompl : (univ.filter (fun g : Γ => (fixedLines g.val).Nonempty)).card + (fixedFree p).card =
      Fintype.card Γ := by
    simpa [fixedFree] using card_filter_add_card_filter_not (s := (univ : Finset Γ))
      (fun g => (fixedLines g.val).Nonempty)
  rw [← Nat.card_eq_fintype_card, projectiveGroup_card] at hcompl
  have hcompl' := congrArg (fun n : ℕ => (n : ℂ)) hcompl
  push_cast [Nat.cast_sub (by omega : 1 ≤ p)] at hcompl'
  apply Nat.cast_injective (R := ℂ)
  push_cast [Nat.cast_sub (by omega : 1 ≤ p)]
  field_simp at h
  linear_combination (norm := ring_nf) 2*hcompl' - h

private theorem index_fixedFree (z : D) : indexedNonsplit z ∈ fixedFree p := by
  simp only [fixedFree, mem_filter, mem_univ, true_and, indexedNonsplit]
  exact fixedLines_nonsplit _ _ _ z.2.property

/-- A fiber bound and the total count force equality for every nonsplit element. -/
private theorem fiber_eq_two
    (H : ∀ g : Γ, (univ.filter (fun z : D => indexedNonsplit z = g)).card ≤ 2)
    (g : Γ) (hg : g ∈ fixedFree p) :
    (univ.filter (fun z : D => indexedNonsplit z = g)).card = 2 := by
  classical
  let n (h : Γ) := (univ.filter (fun z : D => indexedNonsplit z = h)).card
  have hsum : ∑ h ∈ fixedFree p, n h = 2 * (fixedFree p).card := by
    dsimp only [n]
    rw [← card_eq_sum_card_fiberwise (f := indexedNonsplit (p := p)) (fun (z : D) (_ : z ∈ univ) => index_fixedFree z), card_univ,
      Fintype.card_prod, movingBasis_card, nontrivialTorus_card, two_mul_fixedFree_card]
  by_contra h
  have hlt : ∑ h ∈ fixedFree p, n h < ∑ _h ∈ fixedFree p, 2 :=
    sum_lt_sum (fun h _ => H h) ⟨g,hg, lt_of_le_of_ne (H g) h⟩
  simp [hsum, mul_comm] at hlt

/-- If each element appears in at most two quadratic bases, the nonsplit class
average follows for every complex class function. -/
theorem nonsplitCount_of_fiber_le_two
    (H : ∀ g : Γ, (univ.filter (fun z : D => indexedNonsplit z = g)).card ≤ 2)
    (α : K) (ha : FiniteField.frobeniusAlgHom k K α ≠ α) : NonsplitCount α ha := by
  classical
  intro F hc
  have fibers : (∑ z : D, F (indexedNonsplit z)) = 2 * ∑ g ∈ fixedFree p, F g := by
    rw [← sum_fiberwise_of_maps_to (fun (z : D) (_ : z ∈ univ) => index_fixedFree z), mul_sum]
    apply sum_congr rfl
    intro g hg
    rw [sum_congr rfl (fun z hz => congrArg F (mem_filter.mp hz).2),
      sum_const, nsmul_eq_mul, fiber_eq_two H g hg, Nat.cast_ofNat]
  have classsum (a : MovingBasis p) (s : NontrivialTorus p) :
      F (indexedNonsplit (a,s)) = F (nonsplitClass α ha s.val) := by
    obtain ⟨g,hg⟩ := nonsplitClass_change_basis ha a.property
    rw [indexedNonsplit, hg]; exact hc _ _
  rw [Fintype.sum_prod_type] at fibers
  simp_rw [classsum, sum_const, card_univ, nsmul_eq_mul, movingBasis_card] at fibers
  have htorus : (∑ s : NontrivialTorus p, F (nonsplitClass α ha s.val)) =
      ∑ s ∈ (univ : Finset U).erase 1, F (nonsplitClass α ha s) := by
    exact sum_bij (fun (s : NontrivialTorus p) _ => s.val) (fun s _ => by simp [s.property])
      (fun _ _ _ _ h => Subtype.ext h) (fun s hs => ⟨⟨s, ne_of_mem_erase hs⟩, mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  rw [htorus] at fibers
  rw [← sum_filter, ← sum_div, ← Nat.card_eq_fintype_card, projectiveGroup_card]
  change _ * ∑ g ∈ fixedFree p, F g = _
  have hp0 : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hp1 : (p:ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.out.one_lt.ne')
  have hs : (p:ℂ)+1 ≠ 0 := by exact_mod_cast (by omega : p+1 ≠ 0)
  push_cast [Nat.cast_sub hp.out.one_le] at fibers ⊢
  field_simp
  linear_combination -fibers

/-- The nonsplit class average for the concrete action on the rational projective line. -/
theorem nonsplitCount (α : K) (ha : FiniteField.frobeniusAlgHom k K α ≠ α) : NonsplitCount α ha :=
  nonsplitCount_of_fiber_le_two nonsplit_fiber_le_two α ha

end Sarkozy.DLK
