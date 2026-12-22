module

public import Supplement.PhysicalUpperStrictTargets
public import Mathlib.Data.Fintype.CardEmbedding

/-! The raw strict SS kernel of §26 on two independent, internally
injective nine-label halves. Restricting one half to its three queried
positions leaves exactly the same number of injective completions for
each admissible ordered triple. -/
@[expose] public section

namespace Sarkozy.RecordInduction.UpperRepair.Nine.Strict

open Finset Sarkozy.PartV

abbrev Position := Fin 3 × Fin 3
abbrev Half (F : Type) := Position ↪ F

private def positionSplit (i : Fin 3) :
    (Fin 3 ⊕ {p : Position // p.1 ≠ i}) ≃ Position where
  toFun := Sum.elim (fun b => (i,b)) Subtype.val
  invFun p := if h : p.1 = i then .inl p.2 else .inr ⟨p,h⟩
  left_inv := by
    rintro (b | ⟨p,h⟩) <;> simp_all
  right_inv := by
    rintro ⟨a,b⟩
    by_cases h : a = i <;> simp [h]

def active {F : Type} (i : Fin 3) (x : Half F) : Fin 3 ↪ F where
  toFun b := x (i,b)
  inj' := fun _ _ h => congrArg Prod.snd (x.injective h)

private def halfSplit {F : Type} (i : Fin 3) :
    Half F ≃ Σ e : Fin 3 ↪ F, {p : Position // p.1 ≠ i} ↪ ↥(Set.range e)ᶜ :=
  (Equiv.embeddingCongr (positionSplit i).symm (Equiv.refl F)).trans
    Equiv.sumEmbeddingEquivSigmaEmbeddingRestricted

private theorem other_count : ∀ i : Fin 3, Fintype.card {p : Position // p.1 ≠ i} = 6 := by
  decide +kernel

/-- The number of nine-label completions when the active triple lies in a
specified set. The six unused positions avoid each other and all three
active values. -/
theorem count_completions {F : Type} [Fintype F] [DecidableEq F]
    (i : Fin 3) (s : Finset (Fin 3 ↪ F)) :
    (univ.filter fun x : Half F => active i x ∈ s).card =
      s.card * (Fintype.card F - 3).descFactorial 6 := by
  classical
  let e := ((halfSplit i (F := F)).subtypeEquiv (p := fun x => active i x ∈ s)
    (q := fun y => y.1 ∈ s) (fun _ => Iff.rfl)).trans (Equiv.subtypeSigmaEquiv _ _)
  have each (d : ↥s) : Fintype.card ({p : Position // p.1 ≠ i} ↪ ↥(Set.range d.val)ᶜ) =
      (Fintype.card F - 3).descFactorial 6 := by
    rw [Fintype.card_embedding_eq, Fintype.card_compl_set, Fintype.card_range, Fintype.card_fin,
      other_count]
  calc
    _ = Fintype.card {x : Half F // active i x ∈ s} := by rw [Fintype.card_subtype]
    _ = Fintype.card (Σ d : ↥s, {p : Position // p.1 ≠ i} ↪ ↥(Set.range d.val)ᶜ) :=
      Fintype.card_congr e
    _ = _ := by
      rw [Fintype.card_sigma]
      simp only [each, sum_const, card_univ, Fintype.card_coe, smul_eq_mul]

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

private def asTuple (e : Fin 3 ↪ F) : F × F × F := (e 0,e 1,e 2)

private def ofTuple (a b c : F) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) : Fin 3 ↪ F where
  toFun := ![a,b,c]
  inj' := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all

private noncomputable def triples (out : Bool) (e : Fin 3 ↪ F) :=
  distinctTriples (neighbors out (e 1) ∩ neighbors out (e 2))
    (neighbors out (e 0) ∩ neighbors out (e 2))
    (neighbors out (e 0) ∩ neighbors out (e 1))

private noncomputable def allowed (out : Bool) (e : Fin 3 ↪ F) : Finset (Fin 3 ↪ F) :=
  univ.filter fun d => asTuple d ∈ triples out e

private theorem allowed_card (out : Bool) (e : Fin 3 ↪ F) :
    (allowed out e).card = targetCount out (e 0) (e 1) (e 2) := by
  classical
  change _ = (triples out e).card
  apply Finset.card_bij (fun d _ => asTuple d)
  · simp [allowed]
  · intro a ha b hb h
    have h₀ := congrArg Prod.fst h
    have h₁ := congrArg (fun s : F × F × F => s.2.1) h
    have h₂ := congrArg (fun s : F × F × F => s.2.2) h
    ext i
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
  · rintro ⟨a,b,c⟩ h
    obtain ⟨_,hab,hbc,hac⟩ := mem_filter.mp h
    let d := ofTuple a b c hab hbc hac
    exact ⟨d,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

private theorem allowed_iff (out : Bool) (e d : Fin 3 ↪ F) :
    d ∈ allowed out e ↔ ∀ a b : Fin 3, a ≠ b → d b ∈ neighbors out (e a) := by
  have h₀₁ : d 0 ≠ d 1 := d.injective.ne (by decide)
  have h₁₂ : d 1 ≠ d 2 := d.injective.ne (by decide)
  have h₀₂ : d 0 ≠ d 2 := d.injective.ne (by decide)
  simp only [allowed, triples, asTuple, distinctTriples, mem_filter, mem_univ, true_and,
    mem_product, mem_inter]
  constructor
  · rintro ⟨⟨⟨h10,h20⟩,⟨h01,h21⟩,h02,h12⟩,_⟩ a b hab
    fin_cases a <;> fin_cases b <;> first | exact (hab rfl).elim | assumption
  · intro h
    exact ⟨⟨⟨h 1 0 (by decide),h 2 0 (by decide)⟩,
      ⟨h 0 1 (by decide),h 2 1 (by decide)⟩,h 0 2 (by decide),h 1 2 (by decide)⟩,
      h₀₁,h₁₂,h₀₂⟩

abbrev Pattern := Fin 2 × Fin 2

def source (φ : Pattern) : Fin 3 := Labellings.matching φ.1 0
def target (φ : Pattern) : Fin 3 := Labellings.matching φ.1 2

def querySet (φ : Pattern) : Finset (Position × Position) := queries (.S,.S) φ

private theorem query_support : ∀ (φ : Pattern) (r : Position × Position),
    r ∈ querySet φ ↔ r.1.1 = source φ ∧ r.2.1 = target φ ∧ r.1.2 ≠ r.2.2 := by
  decide +kernel

/-- Acceptance for the actual six queries of the selected SS pattern. -/
def Gate (φ : Pattern) (x y : Half F) : Prop :=
  ∀ r ∈ querySet φ, quadraticChar F (y r.2 - x r.1) = 1

private theorem gate_iff_six (φ : Pattern) (x y : Half F) :
    Gate φ x y ↔ ∀ a b : Fin 3, a ≠ b →
      quadraticChar F (y (target φ,b) - x (source φ,a)) = 1 := by
  constructor
  · intro h a b hab
    exact h ((source φ,a),(target φ,b)) ((query_support _ _).2 ⟨rfl,rfl,hab⟩)
  · rintro h ⟨⟨i,a⟩,⟨j,b⟩⟩ hr
    obtain ⟨hi,hj,hab⟩ := (query_support _ _).1 hr
    change i = source φ at hi
    change j = target φ at hj
    subst i j
    exact h a b hab

private theorem gate_row (φ : Pattern) (x y : Half F) :
    Gate φ x y ↔ active (target φ) y ∈ allowed true (active (source φ) x) := by
  rw [gate_iff_six, allowed_iff]
  simp only [neighbors, ↓reduceIte, mem_filter, mem_univ, true_and]
  rfl

private theorem gate_column (φ : Pattern) (x y : Half F) :
    Gate φ x y ↔ active (source φ) x ∈ allowed false (active (target φ) y) := by
  rw [gate_iff_six, allowed_iff]
  simp only [neighbors, Bool.false_eq_true, ↓reduceIte, mem_filter, mem_univ, true_and]
  exact ⟨fun h b a hab => h a b hab.symm, fun h a b hab => h b a hab.symm⟩

/-- Fix one injective nine-label half and count all compatible opposite
halves. Choosing `true` fixes the source, and `false` fixes the target. -/
noncomputable def mass (out : Bool) (φ : Pattern) (x : Half F) : ℕ := by
  classical
  exact (univ.filter fun y : Half F => if out then Gate φ x y else Gate φ y x).card

def pins (out : Bool) (φ : Pattern) (x : Half F) :=
  active (if out then source φ else target φ) x

theorem mass_eq (out : Bool) (φ : Pattern) (x : Half F) :
    mass out φ x = targetCount out (pins out φ x 0) (pins out φ x 1) (pins out φ x 2) *
      (Fintype.card F - 3).descFactorial 6 := by
  classical
  cases out
  · simpa [mass, pins, gate_column, allowed_card] using
      count_completions (source φ) (allowed false (active (target φ) x))
  · simpa [mass, pins, gate_row, allowed_card] using
      count_completions (target φ) (allowed true (active (source φ) x))

/-- Pointwise comparison of full nine-label row or column masses. -/
theorem mass_ratio (out₁ out₂ : Bool) (φ ψ : Pattern) (x y : Half F)
    (hF : ringChar F ≠ 2) (h3 : Fintype.card F % 4 = 3) (hsize : 166 ≤ Fintype.card F) :
    (mass out₁ φ x : ℝ) ≤ (1 + 13 / (Fintype.card F : ℝ)) * mass out₂ ψ y := by
  let a := pins out₁ φ x
  let b := pins out₂ ψ y
  have h := strict_ratio out₁ out₂ hF h3 hsize (a 0) (a 1) (a 2) (b 0) (b 1) (b 2)
    (a.injective.ne (by decide)) (a.injective.ne (by decide)) (a.injective.ne (by decide))
    (b.injective.ne (by decide)) (b.injective.ne (by decide)) (b.injective.ne (by decide))
  simp only [mass_eq, Nat.cast_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)

end Sarkozy.RecordInduction.UpperRepair.Nine.Strict
