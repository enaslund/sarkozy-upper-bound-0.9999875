module

public import Supplement.PairCharacterIdentityTori
public import Supplement.ProjectiveCharacterInputs

/-! The character of the ordered-pair representation of PGL₂. Both members
of each inverse pair of regular torus characters occur in the displayed
identity, so the ordered-pair character has coefficient two. -/

@[expose] public section

namespace Sarkozy.DLK.PairIdentity

open Finset Representation Sarkozy.Characters

variable {p : ℕ} [hp : Fact p.Prime] {hp2 : p ≠ 2}

local notation "Γ" => ProjectiveGroup p
local notation "Kp" => GaloisField p 2
local notation "U" => NormOneTorus (ZMod p) Kp
noncomputable local instance : Fintype Kp := Fintype.ofFinite _
attribute [local instance] torusFintype
noncomputable local instance : Fintype Γ := Fintype.ofFinite _

private noncomputable def splitSign (p : ℕ) [Fact p.Prime] : (ZMod p)ˣ →* ℂˣ :=
  MulChar.equivToUnitHom (chiC p)

private theorem splitSign_ne (hp2 : p ≠ 2) : splitSign p ≠ 1 := by
  have hχ : chiC p ≠ 1 := by
    apply (MulChar.ringHomComp_ne_one_iff (RingHom.injective_int (Int.castRingHom ℂ))).mpr
    apply quadraticChar_ne_one
    rwa [ZMod.ringChar_zmod_n]
  intro he
  apply hχ
  apply MulChar.ext
  intro a
  simpa only [splitSign, MulChar.coe_equivToUnitHom, MonoidHom.one_apply, Units.val_one,
    MulChar.one_apply a.isUnit] using congrArg Units.val (DFunLike.congr_fun he a)

private theorem splitSign_sq (p : ℕ) [Fact p.Prime] : (splitSign p)^2 = 1 := by
  ext1 a
  apply Units.ext
  change (chiC p (a : ZMod p))^2 = 1
  change ((quadraticChar (ZMod p) (a : ZMod p) : ℤ) : ℂ)^2 = 1
  exact_mod_cast quadraticChar_sq_one a.ne_zero

private theorem nonsplit_sq (hp2 : p ≠ 2) : (normOneParity (K := Kp) hp2)^2 = 1 := by
  ext1 s
  change (normOneParity hp2 s)^2 = 1
  have he : (normOneParity hp2 s)⁻¹ = normOneParity hp2 s :=
    DFunLike.congr_fun (normOneParity_inv (K := Kp) hp2) s
  calc _ = (normOneParity hp2 s)⁻¹ * normOneParity hp2 s := by rw [he, sq]
    _ = 1 := inv_mul_cancel _

private theorem counts (hp2 : p ≠ 2) :
    (Fintype.card (Regular (ZMod p)ˣ) : ℂ) = p - 3 ∧
    (Fintype.card (Regular U) : ℂ) = p - 1 := by
  have hsplit := regular_card (splitSign p) (splitSign_ne hp2) (splitSign_sq p)
  have hn := regular_card (normOneParity (K := Kp) hp2)
    (normOneParity_ne_one hp2 (quadratic_rank p)) (nonsplit_sq hp2)
  rw [Fintype.card_units, ZMod.card] at hsplit
  have hnu : Fintype.card U = p+1 := by
    rw [← Nat.card_eq_fintype_card, normOneTorus_card (quadratic_rank p), ZMod.card]
  rw [hnu] at hn
  have hpge : 1 ≤ p := hp.out.one_le
  constructor
  · have h : Fintype.card (Regular (ZMod p)ˣ) + 3 = p := by omega
    have hc := congrArg (Nat.cast (R := ℂ)) h
    push_cast at hc; linear_combination hc
  · have h : Fintype.card (Regular U) + 1 = p := by omega
    have hc := congrArg (Nat.cast (R := ℂ)) h
    push_cast at hc; linear_combination hc

private theorem pair_inv (g : Γ) : (pairRep p).character g⁻¹ = pairCharacter g.val := by
  have h : fixedLines (g⁻¹).val = fixedLines g.val := by
    ext x
    simp only [fixedLines, mem_filter, mem_univ, true_and]
    change g.val.symm x = x ↔ g.val x = x
    rw [Equiv.symm_apply_eq]
    exact eq_comm
  rw [pairRep_character, pairCharacter_eq, pairCharacter_eq g.val, h]

private theorem line_inv (g : Γ) :
    (Principal.onLines (1 : (ZMod p)ˣ →* ℂˣ)).character g⁻¹ = (fixedLines g.val).card := by
  rw [Principal.character_onLines]; simp

private def Identity (D : CuspidalData p hp2) (g : Γ) : Prop :=
  2*(pairRep p).character g + 2 =
    4*(Principal.onLines (1 : (ZMod p)ˣ →* ℂˣ)).character g +
    2*(D.remaining.rep .steinbergTwist).character g +
    (∑ μ : Regular (ZMod p)ˣ, (D.remaining.rep (.principal μ.val μ.property)).character g) +
    (∑ ν : Regular U, (D.remaining.rep (.cuspidal ν.val ν.property)).character g)

private theorem identity_one (D : CuspidalData p hp2) : Identity D 1 := by
  have hpchar : (pairRep p).character 1 = (p+1)*p :=
    (pairRep_character (p := p) 1).trans (by simpa using pairCharacter_one (p := p))
  have hd (c : Series p) : (D.remaining.rep c).character 1 = (c.degree : ℂ) := by
    rw [Representation.char_one]; simp
  have sp : (∑ μ : Regular (ZMod p)ˣ, (D.remaining.rep (.principal μ.val μ.property)).character 1)
      = ∑ _ : Regular (ZMod p)ˣ, ((p : ℂ)+1) := by
    apply sum_congr rfl; intro μ _
    simpa only [Series.degree, Nat.cast_add, Nat.cast_one] using hd (.principal μ.val μ.property)
  have ns : (∑ ν : Regular U, (D.remaining.rep (.cuspidal ν.val ν.property)).character 1)
      = ∑ _ : Regular U, ((p : ℂ)-1) := by
    apply sum_congr rfl; intro ν _
    simpa only [Series.degree, Nat.cast_sub hp.out.one_le, Nat.cast_one]
      using hd (.cuspidal ν.val ν.property)
  have lin : (Principal.onLines (1 : (ZMod p)ˣ →* ℂˣ)).character 1 = (p:ℂ)+1 := by
    rw [Representation.char_one]; simp
  unfold Identity
  rw [hpchar, lin, sp, ns, hd]
  simp only [Series.degree, sum_const, card_univ, nsmul_eq_mul]
  rw [(counts hp2).1, (counts hp2).2]
  ring

private theorem identity_unipotent (D : CuspidalData p hp2) : Identity D (unipotentClass p)⁻¹ := by
  unfold Identity
  simp only [pair_inv, line_inv, show (unipotentClass p).val = projectiveTranslation from rfl,
    pairCharacter_translation, fixedLines_translation, card_singleton, Nat.cast_one,
    (D.remaining.rows _).unipotent, Series.unipotent, sum_const, card_univ, nsmul_eq_mul]
  rw [(counts hp2).1, (counts hp2).2]
  ring

private theorem identity_split (D : CuspidalData p hp2) (a : (ZMod p)ˣ) (ha : a ≠ 1) :
    Identity D (splitDilation p a)⁻¹ := by
  unfold Identity
  simp only [pair_inv, line_inv, show (splitDilation p a).val = projectiveDilation a from rfl,
    pairCharacter_dilation ha, fixedLines_dilation ha, (D.remaining.rows _).split a ha,
    Series.splitValue, sum_const_zero]
  rw [regular_value (splitSign p) (splitSign_ne hp2) (splitSign_sq p) ha]
  norm_num [splitSign, MulChar.coe_equivToUnitHom]

private theorem identity_nonsplit (D : CuspidalData p hp2) (s : U) (hs : s ≠ 1) :
    let α := quadraticBasisElement p
    Identity D (nonsplitClass α.val α.property s)⁻¹ := by
  dsimp only
  have pc : pairCharacter (nonsplitClass (quadraticBasisElement p).val
      (quadraticBasisElement p).property s).val = 0 :=
    pairCharacter_nonsplit (quadratic_rank p) _ _ hs
  have fc : fixedLines (nonsplitClass (quadraticBasisElement p).val
      (quadraticBasisElement p).property s).val = ∅ :=
    fixedLines_nonsplit (quadratic_rank p) _ _ hs
  unfold Identity
  simp only [pair_inv, line_inv, pc, fc, card_empty, Nat.cast_zero,
    (D.remaining.rows _).nonsplit s hs, Series.nonsplitValue, sum_const_zero, sum_neg_distrib]
  rw [regular_value (normOneParity (K := Kp) hp2) (normOneParity_ne_one hp2 (quadratic_rank p))
    (nonsplit_sq hp2) hs]
  ring

private theorem classtest (P : Γ → Prop) (h : ∀ k g, P (k*g*k⁻¹) ↔ P g)
    (h1 : P 1) (hu : P (unipotentClass p)) (hs : ∀ a, a ≠ 1 → P (splitDilation p a))
    (hn : ∀ s, s ≠ 1 → P (nonsplitClass (quadraticBasisElement p).val (quadraticBasisElement p).property s)) :
    ∀ g, P g := by
  classical
  let F : Γ → ℂ := fun g => if P g then 0 else 1
  have hc := projective_class_count (quadraticBasisElement p).val (quadraticBasisElement p).property
    F (fun k g => by simp [F, h k g])
  have hsz : ∑ a ∈ (univ : Finset (ZMod p)ˣ).erase 1, F (splitDilation p a) / ((p : ℂ)-1) = 0 :=
    sum_eq_zero fun a ha => by simp [F, hs a (ne_of_mem_erase ha)]
  have hnz : ∑ s ∈ (univ : Finset U).erase 1, F (nonsplitClass (quadraticBasisElement p).val
      (quadraticBasisElement p).property s) / ((p : ℂ)+1) = 0 :=
    sum_eq_zero fun s hs => by simp [F, hn s (ne_of_mem_erase hs)]
  rw [hsz, hnz] at hc
  have hz : ∑ g, F g = 0 := by
    have h0 : (Fintype.card Γ : ℂ)⁻¹ * (∑ g, F g) = 0 := by simpa [F, h1, hu] using hc
    exact (mul_eq_zero.mp h0).resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
  have hz' : (univ.filter fun g : Γ => ¬P g).card = 0 := by
    have : ((univ.filter fun g : Γ => ¬P g).card : ℂ) = ∑ g, F g := by
      rw [natCast_card_filter]
      simp only [F, ite_not]
    exact_mod_cast this.trans hz
  intro g
  by_contra hg
  exact (card_pos.mpr ⟨g, mem_filter.mpr ⟨mem_univ _, hg⟩⟩).ne' hz'

/-- The ordered-pair character with all regular split and nonsplit characters
indexed separately from their inverses. -/
theorem character (D : CuspidalData p hp2) (g : Γ) :
    2*(pairRep p).character g + 2 =
      4*(Principal.onLines (1 : (ZMod p)ˣ →* ℂˣ)).character g +
      2*(D.remaining.rep .steinbergTwist).character g +
      (∑ μ : Regular (ZMod p)ˣ, (D.remaining.rep (.principal μ.val μ.property)).character g) +
      (∑ ν : Regular U, (D.remaining.rep (.cuspidal ν.val ν.property)).character g) := by
  have hh (k x : Γ) : Identity D (k*x*k⁻¹)⁻¹ ↔ Identity D x⁻¹ := by
    simp only [Identity, mul_inv_rev, inv_inv, ← mul_assoc, Representation.char_conj]
  have ht := classtest (fun x => Identity D x⁻¹) hh (by simpa using identity_one D)
    (identity_unipotent D) (identity_split D) (identity_nonsplit D) g⁻¹
  simpa only [inv_inv, Identity] using ht

end Sarkozy.DLK.PairIdentity
