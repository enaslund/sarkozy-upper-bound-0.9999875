module

public import Supplement.ProjectiveAffine

/-! The rational part of the class-count formula in §15, by counting incidences
between a projectivity and its fixed points on the rational projective line. -/

@[expose] public section

namespace Sarkozy.DLK
open Finset Sarkozy.Target
open scoped Classical

variable {p : ℕ} [Fact p.Prime]
local notation "k" => ZMod p
local notation "Γ" => ProjectiveGroup p
local notation "P" => Option (ZMod p)
noncomputable local instance classCountGroupFintype : Fintype Γ := Fintype.ofFinite _

namespace Affine

private theorem move_infty (x : P) : ∃ g : Γ, g.val none = x := by
  cases x with
  | none => exact ⟨1,rfl⟩
  | some z =>
    let v : distinctPairs p := ⟨(none,some z), by simp [distinctPairs]⟩
    obtain ⟨g,hg⟩ := projectivePairAction_transitive v
    exact ⟨g, congrArg (fun w : distinctPairs p => w.val.2) hg⟩

private theorem sum_at_line (H : Γ → ℂ) (hc : ∀ h g, H (h*g*h⁻¹) = H g) (x : P) :
    (∑ g : Γ, if g.val x = x then H g else 0) = ∑ z : kˣ × k, H (affine z.1 z.2) := by
  classical
  obtain ⟨h, rfl⟩ := move_infty x
  let e := (MulAut.conj h).toEquiv
  calc
    _ = ∑ g : Γ, if (h*g*h⁻¹).val (h.val none) = h.val none then H (h*g*h⁻¹) else 0 :=
      (Equiv.sum_comp e _).symm
    _ = ∑ g : Γ, if g.val none = none then H g else 0 := by
      apply sum_congr rfl
      intro g _
      change (if h.val (g.val (h.val.symm (h.val none))) = h.val none then _ else _) = _
      simp only [Equiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq, hc]
    _ = _ := by
      rw [← sum_filter]
      symm
      apply sum_bij (fun (z : kˣ × k) _ => affine z.1 z.2)
      · intro z _; simp
      · intro a _ b _ h; exact @affine_injective p _ a b h
      · intro g hg
        obtain ⟨a,b,hab⟩ := affine_of_fixes_infty g (mem_filter.mp hg).2
        exact ⟨(a,b), mem_univ _, hab⟩
      · intros; rfl

private noncomputable def share (F : Γ → ℂ) (g : Γ) : ℂ := F g / (fixedLines g.val).card

private theorem sum_shares (F : Γ → ℂ) (hc : ∀ h g, F (h*g*h⁻¹) = F g) :
    (∑ g : Γ, if (fixedLines g.val).Nonempty then F g else 0) =
      (p+1 : ℂ) * ∑ z : kˣ × k, share F (affine z.1 z.2) := by
  classical
  have hshare (h g : Γ) : share F (h*g*h⁻¹) = share F g := by
    rw [share, share, hc, fixed_count_conj]
  calc
    _ = ∑ g : Γ, ∑ x : P, if g.val x = x then share F g else 0 := by
      apply sum_congr rfl
      intro g _
      rw [← sum_filter]
      change _ = ∑ _x ∈ fixedLines g.val, share F g
      rw [sum_const, nsmul_eq_mul]
      by_cases hn : (fixedLines g.val).Nonempty
      · simp only [hn, ↓reduceIte, share]
        have hne : ((fixedLines g.val).card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr hn).ne'
        field_simp
      · simp [not_nonempty_iff_eq_empty.mp hn]
    _ = _ := by
      rw [sum_comm]
      simp_rw [sum_at_line (share F) hshare]
      simp [Fintype.card_option, ZMod.card]

private theorem affine_share (F : Γ → ℂ) (hc : ∀ h g, F (h*g*h⁻¹) = F g)
    (a : kˣ) (b : k) :
    share F (affine a b) =
      if a = 1 then (if b = 0 then F 1 / (p+1) else F (unipotentClass p))
      else F (splitDilation p a) / 2 := by
  classical
  by_cases ha : a = 1
  · subst a
    simp only [ite_true]
    by_cases hb : b = 0
    · subst b
      simp only [ite_true, affine_one_zero, share]
      have h : fixedLines (1 : Equiv.Perm P) = univ := by ext x; simp [fixedLines]
      simp [h, Fintype.card_option, ZMod.card]
    · simp only [hb, ↓reduceIte]
      rw [share, affine_unipotent hb, hc, fixed_count_conj]
      change _ / ((fixedLines (projectiveTranslation (p := p))).card : ℂ) = _
      simp [fixedLines_translation]
  · simp only [ha, ↓reduceIte]
    rw [share, affine_split ha, hc, fixed_count_conj]
    change _ / ((fixedLines (projectiveDilation a)).card : ℂ) = _
    simp [fixedLines_dilation ha]

/-- The unnormalized sum on elements fixing a rational line. The two fixed
points of each nonidentity split element contribute one half each. -/
theorem sum_with_fixed_line (F : Γ → ℂ) (hc : ∀ h g, F (h*g*h⁻¹) = F g) :
    (∑ g : Γ, if (fixedLines g.val).Nonempty then F g else 0) =
      (p+1 : ℂ) * (F 1 / (p+1) + (p-1) * F (unipotentClass p) +
        ∑ a ∈ (univ : Finset kˣ).erase 1, (p : ℂ) * (F (splitDilation p a) / 2)) := by
  classical
  rw [sum_shares F hc, Fintype.sum_prod_type]
  congr 1
  simp_rw [affine_share F hc]
  rw [← sum_erase_add _ _ (mem_univ (1 : kˣ))]
  simp only [ite_true]
  have inner : (∑ b : k, if b = 0 then F 1 / ((p:ℂ)+1) else F (unipotentClass p)) =
      F 1 / (p+1) + (p-1) * F (unipotentClass p) := by
    rw [← sum_erase_add _ _ (mem_univ (0 : k))]
    simp only [ite_true]
    rw [sum_congr rfl (fun b hb => ite_eq_right (ne_of_mem_erase hb)), sum_const, nsmul_eq_mul,
      card_erase_of_mem (mem_univ _), card_univ, ZMod.card,
      Nat.cast_sub (Fact.out (p := p.Prime)).one_le, Nat.cast_one, add_comm]
  rw [inner, add_comm]
  congr 1
  apply sum_congr rfl
  intro a ha
  simp [ne_of_mem_erase ha, ZMod.card]

end Affine

local notation "K" => GaloisField p 2
local notation "U" => NormOneTorus (ZMod p) K
noncomputable local instance classCountFieldFintype : Fintype K := Fintype.ofFinite _
attribute [local instance] torusFintype

/-- The part of the class average supported on elements without a rational fixed point. -/
def NonsplitCount (α : K) (ha : FiniteField.frobeniusAlgHom k K α ≠ α) : Prop :=
  ∀ F : Γ → ℂ, (∀ h g, F (h*g*h⁻¹) = F g) →
    (Fintype.card Γ : ℂ)⁻¹ * (∑ g : Γ, if fixedLines g.val = ∅ then F g else 0) =
      (1/2 : ℂ) * ∑ s ∈ (univ : Finset U).erase 1, F (nonsplitClass α ha s) / ((p : ℂ)+1)

/-- Reinsert the identity, unipotent and split terms into the class average. -/
theorem NonsplitCount.toClassCount {α : K} {ha : FiniteField.frobeniusAlgHom k K α ≠ α}
    (H : NonsplitCount α ha) : ClassCount α ha := by
  classical
  intro F hc
  have partition : (∑ g : Γ, F g) =
      (∑ g : Γ, if (fixedLines g.val).Nonempty then F g else 0) +
      (∑ g : Γ, if fixedLines g.val = ∅ then F g else 0) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro g _
    by_cases hg : fixedLines g.val = ∅ <;> simp [hg, Finset.nonempty_iff_ne_empty]
  rw [partition, mul_add, H F hc, Affine.sum_with_fixed_line F hc]
  congr 1
  have hp : 1 < p := (Fact.out (p := p.Prime)).one_lt
  have hp' : (1 : ℂ) ≠ p := by exact_mod_cast hp.ne
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsucc : (p : ℂ)+1 ≠ 0 := by exact_mod_cast (by omega : p+1 ≠ 0)
  rw [← Nat.card_eq_fintype_card, projectiveGroup_card]
  push_cast [Nat.cast_sub hp.le]
  simp_rw [show ∀ a : kˣ, (p : ℂ) * (F (splitDilation p a) / 2) =
    (p : ℂ) / 2 * F (splitDilation p a) by intro a; ring]
  rw [← mul_sum, ← sum_div]
  field_simp [sub_ne_zero.mpr hp'.symm]

end Sarkozy.DLK
