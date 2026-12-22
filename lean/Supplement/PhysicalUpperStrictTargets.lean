module

public import Supplement.PhysicalUpperNine
public import Sarkozy.TraceMixing.Paley

/-! The strict SS target count of §26. For three distinct source labels the
six requirements allow k³ − (3k−2)t injective targets, where t is the
number of common neighbors out of all three sources. -/
@[expose] public section

namespace Sarkozy.RecordInduction.UpperRepair.Nine

open Finset Sarkozy.PartV

private def ssPairs (φ : Fin 2 × Fin 2) : Finset ((Fin 3 × Fin 3) × (Fin 3 × Fin 3)) :=
  queries (.S,.S) φ

/-- In each SS pattern, the six old queries project to all off-diagonal
pairs between two disjoint triples of positions. -/
theorem ss_queries : ∀ φ : Pat (state 3),
    (PType.S.pat φ.1 0 ≠ PType.S.pat φ.1 2) ∧
    ∀ a b : Fin 3, ((PType.S.pat φ.1 0,a),(PType.S.pat φ.1 2,b)) ∈ queries (state 3) φ ↔ a ≠ b := by
  change ∀ φ : Fin 2 × Fin 2, Labellings.matching φ.1 0 ≠ Labellings.matching φ.1 2 ∧
    ∀ a b : Fin 3, ((Labellings.matching φ.1 0,a),(Labellings.matching φ.1 2,b)) ∈
      ssPairs φ ↔ a ≠ b
  decide +kernel

variable {X : Type} [DecidableEq X]

def distinctTriples (A B C : Finset X) : Finset (X × X × X) :=
  (A ×ˢ (B ×ˢ C)).filter fun s => s.1 ≠ s.2.1 ∧ s.2.1 ≠ s.2.2 ∧ s.1 ≠ s.2.2

private def same (a b : X) : ℤ := if a = b then 1 else 0

private theorem sum_same (C : Finset X) (b : X) :
    (∑ c ∈ C, same b c) = if b ∈ C then 1 else 0 := by
  simp [same]

private theorem meet_sum (A B : Finset X) :
    (∑ a ∈ A, (if a ∈ B then 1 else 0 : ℤ)) = (A ∩ B).card := by
  rw [← Finset.sum_filter,Finset.filter_mem_eq_inter]
  simp

private theorem count_distinct (A B C : Finset X) :
    ((distinctTriples A B C).card : ℤ) =
      A.card * (B.card : ℤ) * C.card - (A ∩ B).card * (C.card : ℤ) -
      (B ∩ C).card * (A.card : ℤ) - (A ∩ C).card * (B.card : ℤ) +
      2 * ((A ∩ B ∩ C).card : ℤ) := by
  have point (a b c : X) : (if a ≠ b ∧ b ≠ c ∧ a ≠ c then 1 else 0 : ℤ) =
      1 - same a b - same b c - same a c + 2 * (same a b * same a c) := by
    by_cases h : a = b <;> by_cases k : b = c <;> by_cases l : a = c <;> simp_all [same]
  have dbl (a : X) : ∑ b ∈ B, ∑ c ∈ C, same a b * same a c =
      if a ∈ B ∧ a ∈ C then 1 else 0 := by
    simp_rw [← mul_sum, ← sum_mul, sum_same]
    split_ifs <;> simp_all
  have h₃ : (∑ a ∈ A, (if a ∈ B ∧ a ∈ C then 1 else 0 : ℤ)) = (A ∩ B ∩ C).card := by
    simpa only [mem_inter,inter_assoc] using meet_sum A (B ∩ C)
  calc
    ((distinctTriples A B C).card : ℤ) =
        ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, (if a ≠ b ∧ b ≠ c ∧ a ≠ c then 1 else 0 : ℤ) := by
      have hs : (∑ s ∈ A ×ˢ (B ×ˢ C),
          (if s.1 ≠ s.2.1 ∧ s.2.1 ≠ s.2.2 ∧ s.1 ≠ s.2.2 then 1 else 0 : ℤ)) = ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C,
            (if a ≠ b ∧ b ≠ c ∧ a ≠ c then 1 else 0 : ℤ) := by
        rw [Finset.sum_product]
        apply sum_congr rfl
        intro a _
        rw [Finset.sum_product]
      rw [← hs, ← Finset.sum_filter]
      simp [distinctTriples]
    _ = _ := by
      simp_rw [point, sum_add_distrib, sum_sub_distrib]
      have factor (a : X) : (∑ b ∈ B, ∑ c ∈ C, 2 * (same a b * same a c)) =
          2 * (if a ∈ B ∧ a ∈ C then 1 else 0) := by
        rw [← dbl]
        simp only [mul_sum]
      simp_rw [factor, sum_same]
      simp only [sum_const,nsmul_eq_mul,← mul_sum,sum_same,meet_sum,h₃]
      ring

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

noncomputable def neighbors (out : Bool) (x : F) :=
  univ.filter fun z => quadraticChar F (if out then z-x else x-z) = 1

private theorem pair_count (out : Bool) (hF : ringChar F ≠ 2) (h3 : Fintype.card F % 4 = 3)
    (a b : F) (h : a ≠ b) :
    ((neighbors out a ∩ neighbors out b).card : ℤ) = ((Fintype.card F : ℤ)-3)/4 := by
  cases out with
  | true =>
    have e : neighbors true a ∩ neighbors true b =
        univ.filter fun c => quadraticChar F (c-a) = 1 ∧ quadraticChar F (c-b) = 1 := by
      ext c; simp [neighbors]
    rw [e]
    have hc := TraceMixing.card_common_out hF h3 h
    omega
  | false =>
    have e : neighbors false a ∩ neighbors false b =
        univ.filter fun c => quadraticChar F (a-c) = 1 ∧ quadraticChar F (b-c) = 1 := by
      ext c; simp [neighbors]
    rw [e]
    have hc := TraceMixing.card_common_in hF h3 h
    omega

/-- Exact injective target count for any three distinct physical source
values in a class-three Paley tournament. -/
theorem paley_target_count (out : Bool) (hF : ringChar F ≠ 2) (h3 : Fintype.card F % 4 = 3)
    (x y z : F) (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    let k : ℤ := ((Fintype.card F : ℤ)-3)/4
    let X := neighbors out x
    let Y := neighbors out y
    let Z := neighbors out z
    let t : ℤ := (X ∩ Y ∩ Z).card
    ((distinctTriples (Y ∩ Z) (X ∩ Z) (X ∩ Y)).card : ℤ) = k^3 - (3*k-2)*t := by
  dsimp only
  rw [count_distinct]
  simp only [pair_count out hF h3 _ _ hyz,pair_count out hF h3 _ _ hxz,pair_count out hF h3 _ _ hxy]
  have eq₁ : (neighbors out y ∩ neighbors out z) ∩ (neighbors out x ∩ neighbors out z) =
      neighbors out x ∩ neighbors out y ∩ neighbors out z := by grind
  have eq₂ : (neighbors out x ∩ neighbors out z) ∩ (neighbors out x ∩ neighbors out y) =
      neighbors out x ∩ neighbors out y ∩ neighbors out z := by grind
  have eq₃ : (neighbors out y ∩ neighbors out z) ∩ (neighbors out x ∩ neighbors out y) =
      neighbors out x ∩ neighbors out y ∩ neighbors out z := by grind
  have eq₄ : (neighbors out x ∩ neighbors out y ∩ neighbors out z) ∩ (neighbors out x ∩ neighbors out y) =
      neighbors out x ∩ neighbors out y ∩ neighbors out z := by grind
  rw [eq₁,eq₂,eq₃,eq₄]
  ring

noncomputable def targetCount (out : Bool) (x y z : F) : ℕ :=
  (distinctTriples (neighbors out y ∩ neighbors out z) (neighbors out x ∩ neighbors out z)
    (neighbors out x ∩ neighbors out y)).card

theorem target_range (out : Bool) (hF : ringChar F ≠ 2) (h3 : Fintype.card F % 4 = 3)
    (hsize : 7 ≤ Fintype.card F) (x y z : F) (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    let k : ℤ := ((Fintype.card F : ℤ)-3)/4
    k*(k-1)*(k-2) ≤ (targetCount out x y z : ℤ) ∧ (targetCount out x y z : ℤ) ≤ k^3 := by
  let k : ℤ := ((Fintype.card F : ℤ)-3)/4
  let t : ℤ := (neighbors out x ∩ neighbors out y ∩ neighbors out z).card
  have hk : 1 ≤ k := by unfold k; omega
  have ht : t ≤ k := by
    rw [show k = _ from (pair_count out hF h3 x y hxy).symm]
    unfold t
    exact_mod_cast card_le_card (inter_subset_left (s₁ := neighbors out x ∩ neighbors out y)
      (s₂ := neighbors out z))
  have ht₀ : 0 ≤ t := by unfold t; positivity
  have e : (targetCount out x y z : ℤ) = k^3-(3*k-2)*t := paley_target_count out hF h3 x y z hxy hyz hxz
  change k*(k-1)*(k-2) ≤ _ ∧ _ ≤ k^3
  rw [e]
  constructor
  · nlinarith [mul_nonneg (show 0 ≤ 3*k-2 by omega) (sub_nonneg.mpr ht)]
  · nlinarith [mul_nonneg (show 0 ≤ 3*k-2 by omega) ht₀]

/-- Ratio of any two actual strict target counts, including a row and
a column. The upper prime range lies above the elementary cutoff 166. -/
theorem strict_ratio (out₁ out₂ : Bool) (hF : ringChar F ≠ 2)
    (h3 : Fintype.card F % 4 = 3) (hsize : 166 ≤ Fintype.card F)
    (x y z a b c : F) (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    (targetCount out₁ x y z : ℝ) ≤ (1+13/(Fintype.card F:ℝ))*targetCount out₂ a b c := by
  let n := Fintype.card F
  let k := ((n:ℤ)-3)/4
  have hkr : (4:ℝ) * (k:ℝ) = (n:ℝ)-3 := by
    have e : 4*k = (n:ℤ)-3 := by dsimp [k,n]; omega
    exact_mod_cast e
  have hn : (166 : ℝ) ≤ n := by exact_mod_cast hsize
  have hk : 2 < (k:ℝ) := by linarith
  have hn₀ : 0 < (n:ℝ) := by linarith
  have hi : (targetCount out₁ x y z : ℝ) ≤ (k:ℝ)^3 := by
    exact_mod_cast (target_range out₁ hF h3 (by omega) x y z hxy hyz hxz).2
  have lo : (k:ℝ)*((k:ℝ)-1)*((k:ℝ)-2) ≤ targetCount out₂ a b c := by
    exact_mod_cast (target_range out₂ hF h3 (by omega) a b c hab hbc hac).1
  apply hi.trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_left lo (show 0 ≤ 1+13/(n:ℝ) by positivity))
  have gate : (3*(k:ℝ)-2)*n ≤ 13*((k:ℝ)-1)*((k:ℝ)-2) := by
    nlinarith [mul_nonneg hn₀.le (show (0:ℝ) ≤ n-166 by linarith),
      congrArg (fun u : ℝ => u*(k:ℝ)) hkr, congrArg (fun u : ℝ => u*n) hkr]
  have h := mul_le_mul_of_nonneg_left gate (by linarith : 0 ≤ (k:ℝ))
  rw [show (1:ℝ)+13/(n:ℝ) = ((n:ℝ)+13)/n by field_simp [hn₀.ne'],
    div_mul_eq_mul_div, le_div_iff₀ hn₀]
  linarith only [h]

end Sarkozy.RecordInduction.UpperRepair.Nine
