module

public import Supplement.MiddleRowMatching
public import Sarkozy.NormBoundsPaper2.PairAlgebra

/-! The conditional two-layer matching law is the uniform coupling of disjoint
ordered pairs on the labels outside the middle pair. -/

@[expose] public section

namespace Sarkozy.RecordInduction.MiddleRow

open Finset Sarkozy.Labellings Sarkozy.PartV Sarkozy.FiveType Sarkozy.BlockRows Sarkozy.TailCorr
  Sarkozy.Peyre Sarkozy.NormBoundsPaper2

private def pairTest {X Y : Type} [DecidableEq X] (e : X × X → Y) (f : Y → ℝ)
    (x : X × X) : ℝ := if x.1 = x.2 then 0 else f (e x)

private theorem T_one_pairTest {X Y : Type} [Fintype X] [DecidableEq X]
    (e : X × X → Y) (f : Y → ℝ) :
    T (pairTest e f) (pairTest e (fun _ => 1)) =
      (((Fintype.card X : ℝ)-2)*((Fintype.card X : ℝ)-3)) * ∑ x, pairTest e f x := by
  unfold T
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  have mask (y : X × X) : ind4 x y * pairTest e (fun _ => 1) y = ind4 x y := by
    by_cases h : y.1 = y.2 <;> simp [pairTest, h, ind4_eq]
  simp_rw [mul_assoc, mask, ← mul_sum]
  by_cases h : x.1 = x.2
  · simp [pairTest, h]
  · rw [sum_ind4_row h]; ring

private theorem paired_correlation {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    (μ : FiniteLaw (Y × Y)) (e : X × X → Y) {c : ℝ} (hc : 0 < c)
    (hn : 4 ≤ Fintype.card X)
    (ht : ∀ f g, μ.expect (fun z => f z.1 * g z.2) = c * T (pairTest e f) (pairTest e g)) :
    maxCorr μ Prod.fst Prod.snd ≤ 2 / ((Fintype.card X : ℝ)-2) := by
  let n : ℝ := Fintype.card X
  have hn' : 4 ≤ n := by dsimp [n]; exact_mod_cast hn
  let m := c * ((n-2)*(n-3))
  have hm : 0 < m := mul_pos hc (mul_pos (by linarith) (by linarith))
  have ml (f : Y → ℝ) : μ.expect (fun z => f z.1) = m * ∑ x, pairTest e f x := by
    have h := ht f (fun _ => 1)
    simpa only [mul_one, T_one_pairTest, m, n, mul_assoc] using h
  have mr (g : Y → ℝ) : μ.expect (fun z => g z.2) = m * ∑ x, pairTest e g x := by
    have h := ht (fun _ => 1) g
    rw [T_symm, T_one_pairTest] at h
    simpa only [one_mul, m, n, mul_assoc] using h
  have sq (f : Y → ℝ) (x : X × X) : pairTest e (fun a => f a ^ 2) x = (pairTest e f x)^2 := by
    unfold pairTest; split_ifs <;> simp
  apply maxCorr_le_of_corrLe (div_nonneg (by norm_num) (show 0 ≤ n-2 by linarith))
  intro f g hf hg
  rw [ml] at hf
  rw [mr] at hg
  have H := T_bilin hn (g := pairTest e f) (h := pairTest e g)
    (fun x => by simp [pairTest]) (fun x => by simp [pairTest])
    ((mul_eq_zero.mp hf).resolve_left hm.ne') ((mul_eq_zero.mp hg).resolve_left hm.ne')
  rw [ht, abs_mul, abs_of_pos hc, ml (fun x => f x ^ 2), mr (fun x => g x ^ 2)]
  simp only [sq, Real.sqrt_mul hm.le]
  apply (mul_le_mul_of_nonneg_left H hc.le).trans_eq
  change c * (2 * (n - 3) * _ * _) = 2 / (n - 2) * _ * _
  calc _ = 2 / (n-2) * m * √(∑ x, pairTest e f x ^ 2) * √(∑ x, pairTest e g x ^ 2) := by
          dsimp only [m]
          field_simp [show n-2 ≠ 0 by linarith]
    _ = 2 / (n-2) * (√m * √m) * √(∑ x, pairTest e f x ^ 2) * √(∑ x, pairTest e g x ^ 2) := by
          rw [Real.mul_self_sqrt hm.le]
    _ = _ := by ring

private theorem paired_weights {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    (μ : FiniteLaw (Y × Y)) (e : X × X ↪ Y) (c : ℝ)
    (hsupp : ∀ x y, μ.weight (x,y) ≠ 0 → x ∈ Set.range e ∧ y ∈ Set.range e)
    (hw : ∀ x y, μ.weight (e x,e y) = c * ind4 x y) (f g : Y → ℝ) :
    μ.expect (fun z => f z.1 * g z.2) = c * T (pairTest e f) (pairTest e g) := by
  classical
  let E := e.prodMap e
  let h := fun z : Y × Y => μ.weight z * (f z.1 * g z.2)
  change ∑ z, h z = _
  calc _ = ∑ z ∈ univ.map E, h z := by
          symm
          apply sum_subset (subset_univ _)
          rintro ⟨x,y⟩ _ hxy
          change μ.weight (x,y) * _ = 0
          apply mul_eq_zero_of_left
          by_contra hn
          obtain ⟨⟨a, rfl⟩,⟨b,rfl⟩⟩ := hsupp x y hn
          exact hxy (mem_map.mpr ⟨(a,b),mem_univ _,rfl⟩)
      _ = ∑ z, h (E z) := sum_map _ _ _
      _ = _ := by
          rw [Fintype.sum_prod_type]
          unfold T
          rw [mul_sum]
          refine sum_congr rfl fun x _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun y _ => ?_
          change μ.weight (e x,e y) * (f (e x) * g (e y)) = _
          rw [hw]
          by_cases hx : x.1 = x.2
          · simp [ind4_eq, pairTest, hx]
          by_cases hy : y.1 = y.2
          · simp [ind4_eq, pairTest, hy]
          simp only [pairTest, hx, hy, ↓reduceIte]
          ring

section Middle

variable {F : Type} [Fintype F] [DecidableEq F]

private abbrev outside (b : Fin 2 → F) : Finset F := (univ.image b)ᶜ

private def outerRow (b : Fin 2 → F) : outside b × outside b ↪ (Fin 2 → F) where
  toFun x := ![↑x.1, ↑x.2]
  inj' := by
    intro x y h
    exact Prod.ext (Subtype.ext (congrFun h 0)) (Subtype.ext (congrFun h 1))

private theorem row_in_range (b x : Fin 2 → F) (hx : JInj ![x,b]) :
    x ∈ Set.range (outerRow b) := by
  have h := ((inj2_iff x b).mp hx).2.2
  refine ⟨(⟨x 0, mem_compl.mpr (h 0)⟩, ⟨x 1, mem_compl.mpr (h 1)⟩),?_⟩
  funext i
  fin_cases i <;> rfl

omit [Fintype F] [DecidableEq F] in
private theorem inj_fin_two (u : Fin 2 → F) : Function.Injective u ↔ u 0 ≠ u 1 := by
  constructor
  · exact fun h he => (by decide : (0 : Fin 2) ≠ 1) (h he)
  · intro h i j he
    fin_cases i <;> fin_cases j <;> first | rfl | exact (h he).elim | exact (h he.symm).elim

private theorem inj4_outer (b : Fin 2 → F) (hb : Function.Injective b)
    (x y : outside b × outside b) : JInj ![outerRow b x,b,outerRow b y] ↔
      x.1 ≠ x.2 ∧ y.1 ≠ y.2 ∧ y.1 ≠ x.1 ∧ y.1 ≠ x.2 ∧ y.2 ≠ x.1 ∧ y.2 ≠ x.2 := by
  have hav (z : outside b) : (z : F) ∉ univ.image b := mem_compl.mp z.property
  have ev₀ (z : outside b × outside b) : outerRow b z 0 = ↑z.1 := rfl
  have ev₁ (z : outside b × outside b) : outerRow b z 1 = ↑z.2 := rfl
  have hr (z : F) : z ∈ rng2 (outerRow b x) b ↔
      ((x.1 : F) = z ∨ (x.2 : F) = z) ∨ z ∈ univ.image b := by
    simp [rng2, Fin.exists_fin_two, ev₀, ev₁]
  have hnr (z : outside b) : (z : F) ∉ rng2 (outerRow b x) b ↔ z ≠ x.1 ∧ z ≠ x.2 := by
    rw [hr]
    simp only [hav, or_false, not_or, Subtype.coe_inj]
    exact and_congr ne_comm ne_comm
  have hne (u v : outside b) : ((u : F) ≠ (v : F)) ↔ u ≠ v := not_congr Subtype.coe_inj
  rw [inj3_iff, inj2_iff]
  simp only [hb, inj_fin_two, Fin.forall_fin_two, ev₀, ev₁, hnr, hav, hne]
  tauto

end Middle

/-- At a supported middle pair the disjoint-pair correlation has the Kneser bound
on the complement of the two middle labels. -/
theorem two_correlation (p : ℕ) [Fact p.Prime] (hp : 6 ≤ p)
    (hE : (injLabellings (ZMod p) (matchGraph (Fin 2))).Nonempty)
    (b : Fin 2 → ZMod p) (hb : (nuOf (primeLaw p (matchGraph (Fin 2)) hE)).weight b ≠ 0) :
    maxCorr (BlockRows.condLaw (primeLaw p (matchGraph (Fin 2)) hE) b) Prod.fst Prod.snd ≤
      2 / ((p : ℝ)-4) := by
  classical
  let π := primeLaw p (matchGraph (Fin 2)) hE
  let c₀ : ℝ := 1 / ((injLabellings (ZMod p) (matchGraph (Fin 2))).card : ℝ)
  let c := c₀ / (nuOf π).weight b
  have hπ (ω) : π.weight ω = if JInj ω then c₀ else 0 := by
    rw [objLaw_weight]
    change (if (fun z : Fin 3 × Fin 2 => ω z.1 z.2) ∈ injLabellings (ZMod p) (matchGraph (Fin 2))
      then _ else _) = _
    exact if_congr (mem_inj_noEdge (matchGraph (Fin 2)) (fun e => by simp [matchGraph]) _) rfl rfl
  have hbi := inj_of_nu π hπ hb
  have hcard : Fintype.card (outside b) = p-2 := by
    rw [Fintype.card_coe, card_compl, card_image_of_injective _ hbi, card_univ,
      Fintype.card_fin, ZMod.card]
  have hm := lt_of_le_of_ne ((nuOf π).nonneg b) hb.symm
  have hc₀ : 0 < c₀ := one_div_pos.mpr (by exact_mod_cast hE.card_pos)
  have mass (x y) : (BlockRows.condLaw π b).weight (x,y) = if JInj ![x,b,y] then c else 0 := by
    rw [BlockRows.condLaw_weight π hb,hπ]
    split_ifs <;> simp [c]
  have form := paired_weights (BlockRows.condLaw π b) (outerRow b) c (by
    intro x y h
    rw [mass] at h
    by_cases hj : JInj ![x,b,y]
    · exact ⟨row_in_range b x ((inj3_iff x b y).mp hj).1, row_in_range b y (inj2_of_inj3 hj)⟩
    · simp [hj] at h) (by
      intro x y
      rw [mass,ind4_eq,if_congr (inj4_outer b hbi x y) rfl rfl]
      split_ifs <;> ring)
  have H := paired_correlation _ (outerRow b) (div_pos hc₀ hm) (show 4 ≤ Fintype.card (outside b) by
    rw [hcard]; omega) form
  rw [hcard, Nat.cast_sub (show 2 ≤ p by omega)] at H
  convert H using 2
  norm_num
  ring

private theorem two_start_gate : ∀ i : Fin 33,
    4 * (pieceStart i : ℚ) ≤ (matchCoeff i .two * ((pieceStart i : ℚ) - 4))^2 := by decide +kernel

/-- The actual two-layer matching correlation fits the selected rational
coefficient in every middle piece. -/
theorem matching_two (i : Fin 33) (p : ℕ) [Fact p.Prime] (hp : pieceStart i ≤ p)
    (hE : (injLabellings (ZMod p) (matchGraph (Fin 2))).Nonempty)
    (b : Fin 2 → ZMod p) (hb : (nuOf (primeLaw p (matchGraph (Fin 2)) hE)).weight b ≠ 0) :
    maxCorr (BlockRows.condLaw (primeLaw p (matchGraph (Fin 2)) hE) b) Prod.fst Prod.snd ≤
      (matchCoeff i .two : ℝ) * (√(p : ℝ))⁻¹ := by
  let X : ℝ := pieceStart i
  let a : ℝ := matchCoeff i .two
  have hX : (36 : ℝ) < X := BlockAdapter.pieceStart_gt_36 i
  have hXp : X ≤ p := by dsimp [X]; exact_mod_cast hp
  have ha : 0 ≤ a := by
    have hc : ∀ j : Fin 33, 0 ≤ matchCoeff j .two := by decide +kernel
    dsimp [a]; exact_mod_cast hc i
  have hsx := Real.sq_sqrt (show 0 ≤ X by linarith)
  have hsp := Real.sq_sqrt (show (0 : ℝ) ≤ p by positivity)
  have hx : 2 * √X ≤ a*(X-4) := by
    have hc := (Rat.cast_le (K := ℝ)).mpr (two_start_gate i)
    push_cast at hc
    change 4 * X ≤ (a*(X-4))^2 at hc
    have hpos := mul_nonneg ha (show 0 ≤ X-4 by linarith)
    nlinarith [Real.sqrt_nonneg X, sq_nonneg (2*√X + a*(X-4))]
  have hside : √(p : ℝ) * (X-4) ≤ √X * ((p : ℝ)-4) := by
    have hs := Real.sqrt_le_sqrt hXp
    have h := mul_nonneg (sub_nonneg.mpr hs)
      (show 0 ≤ √(p : ℝ) * √X + 4 by positivity)
    have hi : √X * ((p : ℝ)-4) - √(p : ℝ) * (X-4) =
        (√(p : ℝ) - √X) * (√(p : ℝ) * √X + 4) := by
      linear_combination √(p : ℝ) * hsx - √X * hsp
    linarith
  have hp6 : 6 ≤ p := by exact_mod_cast (show (6:ℝ) ≤ p by linarith)
  apply (two_correlation p hp6 hE b hb).trans
  rw [← div_eq_mul_inv, div_le_div_iff₀ (by linarith) (Real.sqrt_pos.mpr (by linarith))]
  apply (mul_le_mul_iff_left₀ (show 0 < X-4 by linarith)).mp
  calc _ = 2 * (√(p : ℝ) * (X-4)) := by ring
    _ ≤ 2 * √X * ((p : ℝ)-4) := by linarith
    _ ≤ a*(X-4)*((p : ℝ)-4) := mul_le_mul_of_nonneg_right hx (by linarith)
    _ = _ := by ring

/-- Folded-law requirements at a two-layer prime. -/
structure TwoFold (i : Fin 33) (p : ℕ) [Fact p.Prime]
    (hE : (injLabellings (ZMod p) (matchGraph (Fin 2))).Nonempty)
    (hF : (injLabellings (ZMod p) (foldGraph (Fin 2))).Nonempty) : Prop where
  corr : ∀ ξ, (nuOf (primeLaw p (matchGraph (Fin 2)) hE)).weight ξ ≠ 0 →
    maxCorr (BlockRows.condLaw (primeLaw p (foldGraph (Fin 2)) hF) ξ) Prod.fst Prod.snd ≤
      (foldCoeff i .two : ℝ) * (√(p : ℝ))⁻¹
  densities : ∀ ξ, (nuOf (primeLaw p (matchGraph (Fin 2)) hE)).weight ξ ≠ 0 →
    ∃ rL rR : (Fin 2 → ZMod p) → ℝ,
      Cuts.HasMarginalDensities (nubOf (primeLaw p (matchGraph (Fin 2)) hE) ξ)
        (BlockRows.condLaw (primeLaw p (foldGraph (Fin 2)) hF) ξ) rL rR ∧
      ∀ x, ((rowR₂ p)⁻¹ ≤ rL x ∧ rL x ≤ rowR₂ p) ∧ ((rowR₂ p)⁻¹ ≤ rR x ∧ rR x ≤ rowR₂ p)

/-- Residual prime-row estimates for the selected pieces, all on the folded law. -/
def FoldPrimeRows (i : Fin 33) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p % 4 = 3 → pieceStart i ≤ p → p < pieceStop i →
    (∀ hE hF, TwoFold i p hE hF) ∧ (∀ hE hF, OneFold i p hE hF)

theorem FoldPrimeRows.toRemainingPrimeRows {i : Fin 33} (h : FoldPrimeRows i) :
    RemainingPrimeRows i := by
  intro p _ h3 hp hp'
  obtain ⟨ht,ho⟩ := h p h3 hp hp'
  exact ⟨fun hE hF => ⟨matching_two i p hp hE, (ht hE hF).corr, (ht hE hF).densities⟩, ho⟩

end Sarkozy.RecordInduction.MiddleRow
