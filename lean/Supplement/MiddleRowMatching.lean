module

public import Supplement.MiddleRowPrimeGates
public import Sarkozy.TailCorr.MatchingE

/-! The one-layer matching law conditioned on the middle label samples its
two outer labels uniformly without replacement from the other labels. -/

@[expose] public section

namespace Sarkozy.RecordInduction.MiddleRow

open Finset Sarkozy.Labellings Sarkozy.PartV Sarkozy.FiveType Sarkozy.BlockRows Sarkozy.TailCorr
  Sarkozy.Peyre

private theorem offDiag_moment {X : Type*} [Fintype X] [DecidableEq X]
    (μ : FiniteLaw (X × X)) (S : Finset X) (c : ℝ)
    (hw : ∀ x y, μ.weight (x,y) = if x ∈ S ∧ y ∈ S ∧ x ≠ y then c else 0)
    (f g : X → ℝ) : μ.expect (fun w => f w.1 * g w.2) =
      c * ((∑ x ∈ S, f x) * (∑ y ∈ S, g y) - ∑ x ∈ S, f x * g x) := by
  unfold FiniteLaw.expect
  rw [Fintype.sum_prod_type]
  have row (x : X) : ∑ y, μ.weight (x,y) * (f x * g y) =
      if x ∈ S then c * f x * ((∑ y ∈ S, g y) - g x) else 0 := by
    by_cases hx : x ∈ S
    · rw [ite_eq_left hx]
      calc ∑ y, μ.weight (x,y) * (f x * g y) = ∑ y ∈ S.erase x, c * f x * g y := by
              calc _ = ∑ y ∈ S.erase x, μ.weight (x,y) * (f x * g y) := by
                     symm
                     apply sum_subset (subset_univ _)
                     intro y _ hy
                     have he : ¬ (x ∈ S ∧ y ∈ S ∧ x ≠ y) :=
                       fun h => hy (mem_erase.mpr ⟨Ne.symm h.2.2, h.2.1⟩)
                     simp [hw, he]
                   _ = _ := sum_congr rfl fun y hy => by
                     obtain ⟨hyx,hyS⟩ := mem_erase.mp hy
                     simp [hw, hx, hyS, Ne.symm hyx, mul_assoc]
        _ = c * f x * ((∑ y ∈ S, g y) - g x) := by
              rw [← Finset.mul_sum]
              congr 1
              linarith [Finset.sum_erase_add S g hx]
    · simp [hw, hx]
  simp only [row]
  rw [← sum_filter]
  simp only [filter_mem_eq_inter, univ_inter, mul_sub, ← mul_assoc, sum_sub_distrib,
    ← sum_mul, ← mul_sum]
  simp only [mul_assoc, mul_sum]

/-- Correlation of a constant-weight sample of two distinct elements of a finite set. -/
theorem offDiag_corr {X : Type*} [Fintype X] [DecidableEq X]
    (μ : FiniteLaw (X × X)) (S : Finset X) {c : ℝ} (hc : 0 < c) (hn : 1 < (S.card : ℝ))
    (hw : ∀ x y, μ.weight (x,y) = if x ∈ S ∧ y ∈ S ∧ x ≠ y then c else 0) :
    maxCorr μ Prod.fst Prod.snd ≤ 1 / ((S.card : ℝ) - 1) := by
  have marg₁ (f : X → ℝ) : μ.expect (fun z => f z.1) = (c * ((S.card : ℝ) - 1)) * ∑ x ∈ S, f x := by
    have h := offDiag_moment μ S c hw f (fun _ => 1)
    simp at h
    rw [h]; ring
  have marg₂ (g : X → ℝ) : μ.expect (fun z => g z.2) = (c * ((S.card : ℝ) - 1)) * ∑ x ∈ S, g x := by
    have h := offDiag_moment μ S c hw (fun _ => 1) g
    simp at h
    rw [h]; ring
  apply maxCorr_le_of_corrLe (by positivity)
  intro f g hf _
  have hf0 := (mul_eq_zero.mp ((marg₁ f).symm.trans hf)).resolve_left (by positivity)
  have he := offDiag_moment μ S c hw f g
  rw [hf0, zero_mul, zero_sub, mul_neg] at he
  have hprod := marg₁ (fun x => f x * g x)
  have hcs := μ.abs_expect_mul_le (fun z => f z.1) (fun z => g z.1)
  have hsym : μ.expect (fun z => g z.1 ^ 2) = μ.expect (fun z => g z.2 ^ 2) :=
    (marg₁ (fun x => g x ^ 2)).trans (marg₂ (fun x => g x ^ 2)).symm
  rw [hsym] at hcs
  rw [he, abs_neg]
  calc _ = (1 / ((S.card : ℝ) - 1)) * |μ.expect (fun z => f z.1 * g z.1)| := by
          simp only [hprod, abs_mul, abs_of_pos hc, abs_of_pos (sub_pos.mpr hn)]
          field_simp [ne_of_gt (sub_pos.mpr hn)]
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hcs (by positivity)

private theorem inj_one {F : Type*} [Fintype F] [DecidableEq F] (x b y : Fin 1 → F) :
    JInj ![x,b,y] ↔ x ≠ b ∧ y ≠ b ∧ x ≠ y := by
  have ev (u v : Fin 1 → F) : u 0 = v 0 ↔ u = v :=
    ⟨fun h => funext (fun i => by rw [Subsingleton.elim i 0]; exact h), fun h => h ▸ rfl⟩
  have eqs (u : Fin 1 → F) : univ.image u = {u 0} := by
    ext z; simp
  have inj (u : Fin 1 → F) : Function.Injective u := fun _ _ _ => Subsingleton.elim _ _
  have hr : rng2 x b = {x 0, b 0} := by
    ext z
    simp only [rng2, mem_image, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro ⟨⟨i,q⟩,rfl⟩
      obtain rfl := Subsingleton.elim q 0
      fin_cases i <;> simp
    · rintro (rfl | rfl)
      · exact ⟨(0,0), rfl⟩
      · exact ⟨(1,0), rfl⟩
  simp only [inj3_iff, inj2_iff, hr, eqs, inj, true_and, Fin.forall_fin_one,
    mem_insert, mem_singleton, ev, not_or]
  constructor
  · rintro ⟨hxb,hyx,hyb⟩; exact ⟨hxb, hyb, Ne.symm hyx⟩
  · rintro ⟨hxb,hyb,hxy⟩; exact ⟨hxb, Ne.symm hxy, hyb⟩

/-- Given the middle label, the two outer labels are distinct and uniform on the
remaining labels. Their maximal correlation is at most the inverse of p − 2. -/
theorem one_correlation (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p)
    (hE : (injLabellings (ZMod p) (matchGraph (Fin 1))).Nonempty)
    (b : Fin 1 → ZMod p) (hb : (nuOf (primeLaw p (matchGraph (Fin 1)) hE)).weight b ≠ 0) :
    maxCorr (BlockRows.condLaw (primeLaw p (matchGraph (Fin 1)) hE) b) Prod.fst Prod.snd ≤
      1 / ((p : ℝ)-2) := by
  let π := primeLaw p (matchGraph (Fin 1)) hE
  let S : Finset (Fin 1 → ZMod p) := univ.erase b
  have hcard : (S.card : ℝ) = (p : ℝ)-1 := by
    have hp' : 1 ≤ p := by omega
    have hn : S.card = p-1 := by simp [S, ZMod.card]
    exact_mod_cast (show (S.card : ℤ) = (p : ℤ)-1 by rw [hn, Int.natCast_sub hp']; norm_num)
  let c : ℝ := (1 / ((injLabellings (ZMod p) (matchGraph (Fin 1))).card : ℝ)) / (nuOf π).weight b
  have hw (x y) : (BlockRows.condLaw π b).weight (x,y) =
      if x ∈ S ∧ y ∈ S ∧ x ≠ y then c else 0 := by
    rw [BlockRows.condLaw_weight π hb, objLaw_weight]
    change (if (fun z : Fin 3 × Fin 1 => ![x,b,y] z.1 z.2) ∈
      injLabellings (ZMod p) (matchGraph (Fin 1)) then _ else _) / _ = _
    have he : ((fun z : Fin 3 × Fin 1 => ![x,b,y] z.1 z.2) ∈
        injLabellings (ZMod p) (matchGraph (Fin 1))) ↔ x ∈ S ∧ y ∈ S ∧ x ≠ y := by
      apply (mem_inj_noEdge (matchGraph (Fin 1)) (fun e => by simp [matchGraph]) _).trans
      simpa only [JInj, S, mem_erase, mem_univ, and_true] using inj_one x b y
    by_cases ok : x ∈ S ∧ y ∈ S ∧ x ≠ y
    · rw [ite_eq_left (he.mpr ok), ite_eq_left ok]
    · rw [ite_eq_right (he.not.mpr ok), ite_eq_right ok, zero_div]
  have hc0 : 0 < ((injLabellings (ZMod p) (matchGraph (Fin 1))).card : ℝ) := by
    exact_mod_cast hE.card_pos
  have hm := lt_of_le_of_ne ((nuOf π).nonneg b) hb.symm
  have hreal : (3:ℝ) ≤ p := by exact_mod_cast hp
  have h := offDiag_corr _ S (c := c) (by dsimp [c]; positivity) (by linarith) hw
  rw [hcard, sub_sub] at h
  norm_num at h
  simpa only [one_div, π] using h

private theorem start_gate : ∀ i : Fin 33,
    (pieceStart i : ℚ) ≤ (matchCoeff i .one * ((pieceStart i : ℚ) - 2))^2 := by decide +kernel

/-- Matching-row correlation for a single layer at the recorded coefficient. -/
theorem matching_one (i : Fin 33) (p : ℕ) [Fact p.Prime] (hp : pieceStart i ≤ p)
    (hE : (injLabellings (ZMod p) (matchGraph (Fin 1))).Nonempty)
    (b : Fin 1 → ZMod p) (hb : (nuOf (primeLaw p (matchGraph (Fin 1)) hE)).weight b ≠ 0) :
    maxCorr (BlockRows.condLaw (primeLaw p (matchGraph (Fin 1)) hE) b) Prod.fst Prod.snd ≤
      (matchCoeff i .one : ℝ) * (√(p : ℝ))⁻¹ := by
  let X : ℝ := pieceStart i
  let a : ℝ := matchCoeff i .one
  have hX : (36 : ℝ) < X := BlockAdapter.pieceStart_gt_36 i
  have hXp : X ≤ p := by dsimp [X]; exact_mod_cast hp
  have ha : 0 ≤ a := by
    have hc : ∀ j : Fin 33, 0 ≤ matchCoeff j .one := by decide +kernel
    dsimp [a]; exact_mod_cast hc i
  have hsx := Real.sq_sqrt (show 0 ≤ X by linarith)
  have hsp := Real.sq_sqrt (show (0 : ℝ) ≤ p by positivity)
  have hx : √X ≤ a*(X-2) :=
    Real.sqrt_le_iff.mpr ⟨mul_nonneg ha (by linarith), by
      have hc := (Rat.cast_le (K := ℝ)).mpr (start_gate i)
      push_cast at hc; exact hc⟩
  have hside : √(p : ℝ) * (X-2) ≤ √X * ((p : ℝ)-2) := by
    have hs := Real.sqrt_le_sqrt hXp
    have h := mul_nonneg (sub_nonneg.mpr hs)
      (show 0 ≤ √(p : ℝ) * √X + 2 by positivity)
    have hi : √X * ((p : ℝ)-2) - √(p : ℝ) * (X-2) =
        (√(p : ℝ) - √X) * (√(p : ℝ) * √X + 2) := by
      linear_combination √(p : ℝ) * hsx - √X * hsp
    linarith
  have hp3 : 3 ≤ p := by exact_mod_cast (show (3:ℝ) ≤ p by linarith)
  apply (one_correlation p hp3 hE b hb).trans
  rw [← div_eq_mul_inv, div_le_div_iff₀ (by linarith) (Real.sqrt_pos.mpr (by linarith)), one_mul]
  apply (mul_le_mul_iff_left₀ (show 0 < X-2 by linarith)).mp
  calc _ = √(p : ℝ) * (X-2) := by ring
    _ ≤ _ := hside
    _ ≤ a*(X-2)*((p : ℝ)-2) := mul_le_mul_of_nonneg_right hx (by linarith)
    _ = _ := by ring

/-- Only the two fold estimates remain at a one-layer prime. -/
structure OneFold (i : Fin 33) (p : ℕ) [Fact p.Prime]
    (hE : (injLabellings (ZMod p) (matchGraph (Fin 1))).Nonempty)
    (hF : (injLabellings (ZMod p) (foldGraph (Fin 1))).Nonempty) : Prop where
  corr : ∀ ξ, (nuOf (primeLaw p (matchGraph (Fin 1)) hE)).weight ξ ≠ 0 →
    maxCorr (BlockRows.condLaw (primeLaw p (foldGraph (Fin 1)) hF) ξ) Prod.fst Prod.snd ≤
      (foldCoeff i .one : ℝ) * (√(p : ℝ))⁻¹
  densities : ∀ ξ, (nuOf (primeLaw p (matchGraph (Fin 1)) hE)).weight ξ ≠ 0 →
    ∃ rL rR : (Fin 1 → ZMod p) → ℝ,
      Cuts.HasMarginalDensities (nubOf (primeLaw p (matchGraph (Fin 1)) hE) ξ)
        (BlockRows.condLaw (primeLaw p (foldGraph (Fin 1)) hF) ξ) rL rR ∧
      ∀ x, ((rowR₁ p)⁻¹ ≤ rL x ∧ rL x ≤ rowR₁ p) ∧ ((rowR₁ p)⁻¹ ≤ rR x ∧ rR x ≤ rowR₁ p)

def RemainingPrimeRows (i : Fin 33) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p % 4 = 3 → pieceStart i ≤ p → p < pieceStop i →
    (∀ hE hF, RowPrimeCert (Fin 2) p hE hF (foldCoeff i .two) (matchCoeff i .two) (rowR₂ p)) ∧
    (∀ hE hF, OneFold i p hE hF)

theorem RemainingPrimeRows.toPrimeRows {i : Fin 33} (h : RemainingPrimeRows i) : PrimeRows i := by
  intro p _ h3 hp hp'
  obtain ⟨ht,ho⟩ := h p h3 hp hp'
  exact ⟨ht, fun hE hF => ⟨matching_one i p hp hE, (ho hE hF).corr, (ho hE hF).densities⟩⟩

end Sarkozy.RecordInduction.MiddleRow
