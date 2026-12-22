module

public import Supplement.FourCycleProjectionData
public import Supplement.FourCycleActionCharacter

/-! From the pointwise character rows and the conjugacy-class counts of §15
to the multiplicities and class sums used by the projection proof. -/

@[expose] public section

namespace Sarkozy.DLK
open Finset Representation Sarkozy.Characters
open scoped Classical

variable {p : ℕ} [Fact p.Prime]
local notation "Γ" => ProjectiveGroup p
local notation "K" => GaloisField p 2
local notation "U" => NormOneTorus (ZMod p) K
noncomputable local instance : Fintype Γ := Fintype.ofFinite _
noncomputable local instance : Fintype K := Fintype.ofFinite _
attribute [local instance] torusFintype

def unipotentClass (p : ℕ) [Fact p.Prime] : ProjectiveGroup p :=
  ⟨projectiveTranslation, projectiveTranslation_mem⟩

noncomputable def nonsplitClass (α : K)
    (ha : FiniteField.frobeniusAlgHom (ZMod p) K α ≠ α) (s : U) : Γ :=
  ⟨_, normOneProjectivePerm_mem (quadratic_rank p) α ha s⟩

/-- Changing the quadratic basis conjugates the entire nonsplit torus by one projectivity. -/
theorem nonsplitClass_change_basis {α β : K}
    (ha : FiniteField.frobeniusAlgHom (ZMod p) K α ≠ α)
    (hb : FiniteField.frobeniusAlgHom (ZMod p) K β ≠ β) :
    ∃ k : Γ, ∀ s : U, nonsplitClass β hb s = k * nonsplitClass α ha s * k⁻¹ := by
  let B := quadraticCoordEquiv (quadratic_rank p) α ha
  let C := quadraticCoordEquiv (quadratic_rank p) β hb
  let A := B.trans C.symm
  let k : Γ := ⟨projectiveLinearAction p A, A, rfl⟩
  refine ⟨k, fun s => ?_⟩
  obtain ⟨ξ, rfl⟩ := frobeniusRatio_surjective (quadratic_rank p) s
  apply (eq_mul_inv_iff_mul_eq).mpr
  apply Subtype.ext
  change normOneProjectivePerm _ β hb _ * projectiveLinearAction p A =
    projectiveLinearAction p A * normOneProjectivePerm _ α ha _
  rw [← quadraticMultiplication_projective, ← quadraticMultiplication_projective, ← map_mul, ← map_mul]
  apply congrArg (projectiveLinearAction p)
  apply LinearEquiv.ext
  intro v
  change C.symm ((ξ : K) * C (C.symm (B v))) = C.symm (B (B.symm ((ξ : K) * B v)))
  rw [C.apply_symm_apply, B.apply_symm_apply]

/-- The normalized class-count formula, valid for every complex class function. -/
def ClassCount (α : K) (ha : FiniteField.frobeniusAlgHom (ZMod p) K α ≠ α) : Prop :=
  ∀ F : Γ → ℂ, (∀ k g, F (k*g*k⁻¹) = F g) →
    (Fintype.card Γ : ℂ)⁻¹ * ∑ g, F g =
      F 1 / ((p : ℂ) * ((p : ℂ)-1) * ((p : ℂ)+1)) + F (unipotentClass p) / p +
      (1/2 : ℂ) * ∑ a ∈ (univ : Finset (ZMod p)ˣ).erase 1, F (splitDilation p a) / ((p : ℂ)-1) +
      (1/2 : ℂ) * ∑ s ∈ (univ : Finset U).erase 1, F (nonsplitClass α ha s) / ((p : ℂ)+1)

theorem ClassCount.change_basis {α β : K}
    {ha : FiniteField.frobeniusAlgHom (ZMod p) K α ≠ α}
    (hb : FiniteField.frobeniusAlgHom (ZMod p) K β ≠ β) (count : ClassCount α ha) :
    ClassCount β hb := by
  obtain ⟨k, hk⟩ := nonsplitClass_change_basis ha hb
  intro F hf
  simpa only [hk, hf] using count F hf

def Series.degree : Series p → ℕ
  | .principal _ _ => p+1
  | .cuspidal _ _ => p-1
  | .steinbergTwist => p

/-- Three columns of the character table. The inverse in the character argument
is the one in the projector; the paper's rows are invariant under inversion. -/
structure SeriesRows (c : Series p) (hp2 : p ≠ 2) (α : K)
    (ha : FiniteField.frobeniusAlgHom (ZMod p) K α ≠ α)
    (σ : Representation ℂ Γ (Fin c.degree → ℂ)) : Prop where
  unipotent : σ.character (unipotentClass p)⁻¹ = c.unipotent
  split : ∀ a : (ZMod p)ˣ, a ≠ 1 → σ.character (splitDilation p a)⁻¹ = c.splitValue a
  nonsplit : ∀ s : U, s ≠ 1 → σ.character (nonsplitClass α ha s)⁻¹ = c.nonsplitValue hp2 s

private theorem invCharClass {d : ℕ} (σ : Representation ℂ Γ (Fin d → ℂ)) (g k : Γ) :
    σ.character (k*g*k⁻¹)⁻¹ = σ.character g⁻¹ := by
  simp only [mul_inv_rev, inv_inv, ← mul_assoc, Representation.char_conj]

theorem SeriesRows.change_basis {c : Series p} {hp2 : p ≠ 2} {α β : K}
    {ha : FiniteField.frobeniusAlgHom (ZMod p) K α ≠ α}
    (hb : FiniteField.frobeniusAlgHom (ZMod p) K β ≠ β)
    {σ : Representation ℂ Γ (Fin c.degree → ℂ)} (rows : SeriesRows c hp2 α ha σ) :
    SeriesRows c hp2 β hb σ := by
  obtain ⟨k, hk⟩ := nonsplitClass_change_basis ha hb
  exact ⟨rows.unipotent, rows.split, fun s hs => by rw [hk, invCharClass, rows.nonsplit s hs]⟩

theorem SeriesRows.classAverage {c : Series p} {hp2 : p ≠ 2} {α : K}
    {ha : FiniteField.frobeniusAlgHom (ZMod p) K α ≠ α}
    {σ : Representation ℂ Γ (Fin c.degree → ℂ)} (rows : SeriesRows c hp2 α ha σ)
    (count : ClassCount α ha) (F : Equiv.Perm (Option (ZMod p)) → ℂ)
    (hf : ∀ k g : Γ, F (k*g*k⁻¹).val = F g.val) (h₁ : F 1 = 0) :
    (Fintype.card Γ : ℂ)⁻¹ * ∑ g : Γ, σ.character g⁻¹ * F g.val =
      c.sample hp2 α ha F := by
  have h := count (fun g => σ.character g⁻¹ * F g.val)
    (fun k g => by rw [invCharClass, hf])
  rw [h]
  change _ * F 1 / _ + _ + _ + _ = _
  rw [h₁, mul_zero, zero_div, zero_add, rows.unipotent]
  unfold Series.sample
  congr 1
  · congr 1
    congr 1
    apply sum_congr rfl
    intro a hab
    rw [rows.split a (ne_of_mem_erase hab)]
    change _ * F (projectiveDilation a) / _ = _
    ring
  · congr 1
    apply sum_congr rfl
    intro s hs
    rw [rows.nonsplit s (ne_of_mem_erase hs)]
    change _ * F (normOneProjectivePerm (quadratic_rank p) α ha s) / _ = _
    ring

private theorem sum_off_one_char {χ : (ZMod p)ˣ →* ℂˣ} (hχ : χ ≠ 1) :
    ∑ a ∈ (univ : Finset (ZMod p)ˣ).erase 1, (χ a : ℂ) = -1 := by
  let φ := (Units.coeHom ℂ).comp χ
  have hφ : φ ≠ 1 := by
    intro he
    exact hχ (MonoidHom.ext fun a => Units.ext (DFunLike.congr_fun he a))
  have hsum : (∑ a : (ZMod p)ˣ, (χ a : ℂ)) = 0 := by simpa [hφ, φ] using sum_hom_units φ
  rw [sum_erase_eq_sub (by simp), hsum, map_one, Units.val_one, zero_sub]

theorem Series.degree_add_splitSum (c : Series p) (hp2 : p ≠ 2) :
    (c.degree : ℂ) + ∑ a ∈ (univ : Finset (ZMod p)ˣ).erase 1, c.splitValue a = (p : ℂ)-1 := by
  cases c with
  | principal μ hμ =>
    have hμ₀ : μ ≠ 1 := fun e => hμ (by rw [e]; ext x; simp only [MonoidHom.pow_apply, MonoidHom.one_apply, one_pow])
    have hinv : μ⁻¹ ≠ 1 := by
      intro e
      apply hμ₀
      apply MonoidHom.ext
      intro a
      exact inv_eq_one.mp (show (μ a)⁻¹ = 1 from DFunLike.congr_fun e a)
    simp only [degree, splitValue, Nat.cast_add, Nat.cast_one, sum_add_distrib,
      sum_off_one_char hμ₀, sum_off_one_char hinv]
    ring
  | cuspidal ν hν =>
    simp [degree, splitValue, Nat.cast_sub (Fact.out (p := p.Prime)).one_le]
  | steinbergTwist =>
    let χ := MulChar.equivToUnitHom (chiC p)
    have hχ : chiC p ≠ 1 := by
      apply (MulChar.ringHomComp_ne_one_iff (RingHom.injective_int (Int.castRingHom ℂ))).mpr
      apply quadraticChar_ne_one
      rwa [ZMod.ringChar_zmod_n]
    have hn : χ ≠ 1 := by
      intro e
      apply hχ
      apply MulChar.ext
      intro a
      simpa only [χ, MulChar.coe_equivToUnitHom, MonoidHom.one_apply, Units.val_one,
        MulChar.one_apply a.isUnit] using congrArg Units.val (DFunLike.congr_fun e a)
    change (p : ℂ) + (∑ a ∈ (univ : Finset (ZMod p)ˣ).erase 1, (χ a : ℂ)) = _
    rw [sum_off_one_char hn]
    ring

/-- The permutation character entering Frobenius' multiplicity formula is the
fixed-pair count on the concrete projective action. -/
theorem pairRep_character (g : Γ) : (pairRep p).character g = pairCharacter g.val := by
  change LinearMap.trace ℂ _ (Matrix.toLin' _) = _
  rw [Matrix.trace_toLin'_eq]
  rfl

theorem SeriesRows.multiplicity {c : Series p} {hp2 : p ≠ 2} {α : K}
    {ha : FiniteField.frobeniusAlgHom (ZMod p) K α ≠ α}
    {σ : Representation ℂ Γ (Fin c.degree → ℂ)} (rows : SeriesRows c hp2 α ha σ)
    (count : ClassCount α ha) : Module.finrank ℂ (IntertwiningMap σ (pairRep p)) = 1 := by
  let F (g : Γ) := (pairRep p).character g * σ.character g⁻¹
  have hsum := count F (fun k g => by simp only [F, Representation.char_conj, invCharClass])
  have hm := σ.card_inv_mul_sum_char_mul_char_eq_finrank (pairRep p)
  rw [← Fintype.card_eq_nat_card] at hm
  have h₁ : F 1 = ((((p+1 : ℕ) : ℂ) * p) * (c.degree : ℂ)) := by
    unfold F
    rw [pairRep_character, show (1 : Γ).val = 1 from rfl, pairCharacter_one, inv_one,
      Representation.char_one]
    simp
  have hu : F (unipotentClass p) = 0 := by
    unfold F
    rw [pairRep_character, show (unipotentClass p).val = projectiveTranslation from rfl,
      pairCharacter_translation, zero_mul]
  have hs (a : (ZMod p)ˣ) (h : a ∈ (univ : Finset (ZMod p)ˣ).erase 1) :
      F (splitDilation p a) / ((p : ℂ)-1) = (2 / ((p : ℂ)-1)) * c.splitValue a := by
    unfold F
    rw [pairRep_character, show (splitDilation p a).val = projectiveDilation a from rfl,
      pairCharacter_dilation (ne_of_mem_erase h), rows.split a (ne_of_mem_erase h)]
    ring
  have hn (s : U) (h : s ∈ (univ : Finset U).erase 1) :
      F (nonsplitClass α ha s) / ((p : ℂ)+1) = 0 := by
    unfold F
    rw [pairRep_character, show (nonsplitClass α ha s).val = normOneProjectivePerm (quadratic_rank p) α ha s from rfl,
      pairCharacter_nonsplit (quadratic_rank p) α ha (ne_of_mem_erase h), zero_mul, zero_div]
  rw [h₁, hu, sum_congr rfl hs, ← mul_sum, sum_congr rfl hn] at hsum
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out (p := p.Prime)).ne_zero
  have hp₁ : (p : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (Fact.out (p := p.Prime)).ne_one)
  have hp₂ : (p : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero p
  have d := c.degree_add_splitSum hp2
  have hfin : (Module.finrank ℂ (IntertwiningMap σ (pairRep p)) : ℂ) = 1 := by
    rw [← hm]
    change (Fintype.card Γ : ℂ)⁻¹ * ∑ g, F g = 1
    rw [hsum]
    simp only [sum_const_zero, mul_zero, add_zero, zero_div, Nat.cast_add, Nat.cast_one]
    rw [show (∑ a ∈ (univ : Finset (ZMod p)ˣ).erase 1, c.splitValue a) = ((p : ℂ)-1) - c.degree by linear_combination d]
    field_simp [hp, hp₁, hp₂]
    ring
  exact_mod_cast hfin

/-- Fix an element that extends `1` to a basis of the quadratic field.
The class counts and character rows transport to this choice from any such basis. -/
noncomputable def quadraticBasisElement (p : ℕ) [Fact p.Prime] :
    {α : GaloisField p 2 // FiniteField.frobeniusAlgHom (ZMod p) (GaloisField p 2) α ≠ α} :=
  let h := quadratic_frobenius_moves (quadratic_rank p)
  ⟨h.choose, h.choose_spec⟩

/-- The remaining inputs are the group class counts, the actual representations
with the displayed pointwise character rows, and spanning in the ordered-pair module. -/
structure ProjectiveCharacterTable (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) where
  count : ClassCount (quadraticBasisElement p).val (quadraticBasisElement p).property
  rep : ∀ c : Series p, Representation ℂ (ProjectiveGroup p) (Fin c.degree → ℂ)
  rows : ∀ c : Series p,
    SeriesRows c hp2 (quadraticBasisElement p).val (quadraticBasisElement p).property (rep c)
  spans : Submodule.span ℂ {v : PairSpace p | Elementary p v ∨
    ∃ (c : Series p) (f : IntertwiningMap (rep c) (pairRep p)) (x : Fin c.degree → ℂ), f x = v} = ⊤

noncomputable def ProjectiveCharacterTable.decomposition {hp2 : p ≠ 2} (T : ProjectiveCharacterTable p hp2) :
    PairDecomposition p hp2 where
  α := (quadraticBasisElement p).val
  outside := (quadraticBasisElement p).property
  dim := Series.degree
  rep := T.rep
  multiplicity c := (T.rows c).multiplicity T.count
  classes c := (T.rows c).classAverage T.count
  spans := T.spans

def ProjectiveCharacterTables : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2), Nonempty (ProjectiveCharacterTable p hp2)

theorem constituents_of_characterTables (h : ProjectiveCharacterTables) : ConstituentClassification :=
  constituents_of_pairDecompositions fun p _ hp2 => (h p hp2).map ProjectiveCharacterTable.decomposition

end Sarkozy.DLK
