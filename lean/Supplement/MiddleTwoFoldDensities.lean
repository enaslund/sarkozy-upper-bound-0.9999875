module

public import Supplement.MiddleTwoMatching
public import Supplement.MiddleTwoFoldLaw

/-! Folded two-layer marginal densities after fixing the middle pair. -/

@[expose] public section

namespace Sarkozy.RecordInduction.MiddleRow.FoldTwo

open Finset Sarkozy.Labellings Sarkozy.PartV Sarkozy.FiveType Sarkozy.BlockRows Sarkozy.TailCorr

private theorem normalized_marginal {X : Type} [Fintype X] [DecidableEq X] (ν : FiniteLaw X)
    (S : Finset X) (hS : S.Nonempty) (hν : ∀ x, ν.weight x = if x ∈ S then (S.card : ℝ)⁻¹ else 0)
    (w d : X → ℝ) {c lo hi : ℝ} (hc : 0 < c) (hlo : 0 < lo)
    (hw : ∀ x, w x = if x ∈ S then c*d x else 0) (ht : ∑ x, w x = 1)
    (hd : ∀ x ∈ S, lo ≤ d x ∧ d x ≤ hi) :
    ∃ r : X → ℝ, (∀ x, w x = ν.weight x * r x) ∧
      ∀ x, (hi/lo)⁻¹ ≤ r x ∧ r x ≤ hi/lo := by
  have hcard : (0:ℝ) < S.card := by exact_mod_cast hS.card_pos
  obtain ⟨x₀,hx₀⟩ := hS
  have hR : 1 ≤ hi/lo := (one_le_div hlo).mpr ((hd x₀ hx₀).1.trans (hd x₀ hx₀).2)
  have hs : ∑ x ∈ S, w x = 1 := by
    refine (sum_subset (subset_univ _) (fun y _ hy => ?_)).trans ht
    simp [hw,hy]
  have hpos (x) (hx : x ∈ S) : 0 < w x := by
    rw [hw, ite_eq_left hx]
    exact mul_pos hc (hlo.trans_le (hd x hx).1)
  have hratio (x) (hx : x ∈ S) (y) (hy : y ∈ S) : w x ≤ (hi/lo) * w y := by
    rw [hw, ite_eq_left hx, hw, ite_eq_left hy]
    calc c*d x ≤ c*hi := mul_le_mul_of_nonneg_left (hd x hx).2 hc.le
      _ = hi/lo * (c*lo) := by field_simp
      _ ≤ hi/lo * (c*d y) := by gcongr; exact (hd y hy).1
  refine ⟨fun x => if x ∈ S then w x * S.card else 1, ?_, ?_⟩
  · intro x
    rw [hν]
    by_cases hx : x ∈ S
    · simp only [ite_eq_left hx]
      field_simp
    · simp [hx, hw]
  · intro x
    by_cases hx : x ∈ S
    · simpa only [ite_eq_left hx, hs, div_one] using
        TraceMixing.density_mem_of_ratio S ⟨x₀,hx₀⟩ w hpos hratio x hx
    · simpa only [ite_eq_right hx] using And.intro (inv_le_one_of_one_le₀ hR) hR

variable {p : ℕ} [Fact p.Prime]

private def valid (b : Fin 2 → ZMod p) := univ.filter fun x => JInj ![x,b]

private theorem matching_reference (hp : 19 ≤ p)
    (hE : (injLabellings (ZMod p) (matchGraph (Fin 2))).Nonempty) (b : Fin 2 → ZMod p)
    (hb : (nuOf (primeLaw p (matchGraph (Fin 2)) hE)).weight b ≠ 0) :
    (valid b).Nonempty ∧ ∀ x, (nubOf (primeLaw p (matchGraph (Fin 2)) hE) b).weight x =
      if x ∈ valid b then ((valid b).card : ℝ)⁻¹ else 0 := by
  let π := primeLaw p (matchGraph (Fin 2)) hE
  let c : ℝ := 1 / ((injLabellings (ZMod p) (matchGraph (Fin 2))).card : ℝ)
  have hw (ω) : π.weight ω = if JInj ω then c else 0 := by
    rw [objLaw_weight]
    change (if (fun z : Fin 3 × Fin 2 => ω z.1 z.2) ∈ injLabellings (ZMod p) (matchGraph (Fin 2))
      then _ else _) = _
    exact if_congr (mem_inj_noEdge (matchGraph (Fin 2)) (fun e => by simp [matchGraph]) _) rfl rfl
  have hbi := inj_of_nu π hw hb
  have hM : 0 < cntM (ZMod p) (Fin 2) := by
    simp only [cntM, ZMod.card, Fintype.card_fin, Nat.descFactorial_pos]
    omega
  have hA : 0 < cntA (ZMod p) (Fin 2) := by
    simp only [cntA, ZMod.card, Fintype.card_fin, Nat.descFactorial_pos]
    omega
  have hc : 0 < c := one_div_pos.mpr (by exact_mod_cast hE.card_pos)
  have hcard : (valid b).card = cntA (ZMod p) (Fin 2) := card_inj2 hbi
  refine ⟨card_pos.mp (hcard ▸ hA), fun x => ?_⟩
  rw [hcard]
  simpa only [valid, mem_filter, mem_univ, true_and] using nub_eq π hw hc hM hA hbi x

private noncomputable def lower (p : ℕ) : ℝ := ((p:ℝ)-11)*(p-15)/16
private noncomputable def upper (p : ℕ) : ℝ := ((p:ℝ)-3)*(p-7)/16

private theorem comp_bounds (hp : 19 ≤ p) (h3 : p % 4 = 3)
    (u v a a' : ZMod p) (h : a ≠ a') :
    lower p ≤ (TraceMixing.completions u v a a').card ∧
      ((TraceMixing.completions u v a a').card : ℝ) ≤ upper p := by
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have hs := TraceMixing.class_three_iii_bounds hchar (by rwa [ZMod.card]) (by rwa [ZMod.card]) h u v
  rw [ZMod.card] at hs
  obtain ⟨hL,hU⟩ := hs
  have castLe (a b : ℤ) (h : a ≤ b) : (a : ℝ) ≤ (b : ℝ) := Int.cast_le.mpr h
  have hL' := castLe _ _ hL
  have hU' := castLe _ _ hU
  push_cast at hL' hU'
  unfold lower upper
  constructor <;> linarith

private theorem densities_from_counts (hp : 19 ≤ p) (h3 : p % 4 = 3)
    (hE : (injLabellings (ZMod p) (matchGraph (Fin 2))).Nonempty) (b : Fin 2 → ZMod p)
    (hb : (nuOf (primeLaw p (matchGraph (Fin 2)) hE)).weight b ≠ 0)
    (μ : FiniteLaw ((Fin 2 → ZMod p) × (Fin 2 → ZMod p))) {c : ℝ} (hc : 0 < c)
    (hl : ∀ x, (∑ y, μ.weight (x,y)) = if JInj ![x,b] then
      c * (TraceMixing.completions (b 0) (b 1) (x 0) (x 1)).card else 0)
    (hr : ∀ x, (∑ y, μ.weight (y,x)) = if JInj ![x,b] then
      c * (TraceMixing.completions (-(b 0)) (-(b 1)) (-(x 0)) (-(x 1))).card else 0) :
    ∃ rL rR : (Fin 2 → ZMod p) → ℝ, Cuts.HasMarginalDensities
      (nubOf (primeLaw p (matchGraph (Fin 2)) hE) b) μ rL rR ∧
      ∀ x, ((rowR₂ p)⁻¹ ≤ rL x ∧ rL x ≤ rowR₂ p) ∧ ((rowR₂ p)⁻¹ ≤ rR x ∧ rR x ≤ rowR₂ p) := by
  let ν := nubOf (primeLaw p (matchGraph (Fin 2)) hE) b
  obtain ⟨hS,hν⟩ := matching_reference hp hE b hb
  have hxne (x) (hx : x ∈ valid b) : x 0 ≠ x 1 := by
    obtain ⟨_,hxi,_⟩ := (inj2_iff x b).mp (mem_filter.mp hx).2
    exact fun h => (by decide : (0 : Fin 2) ≠ 1) (hxi h)
  have hp' : (19:ℝ) ≤ p := by exact_mod_cast hp
  have hlo : 0 < lower p := by
    unfold lower
    exact div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)
  have hratio : rowR₂ p = upper p / lower p := by
    exact (div_div_div_cancel_right₀ (by norm_num : (16:ℝ) ≠ 0) _ _).symm
  have htotal : ∑ x, ∑ y, μ.weight (x,y) = 1 := by rw [← Fintype.sum_prod_type]; exact μ.total
  obtain ⟨rL,hlw,hlb⟩ := normalized_marginal ν (valid b) hS hν (fun x => ∑ y, μ.weight (x,y))
    (fun x => ((TraceMixing.completions (b 0) (b 1) (x 0) (x 1)).card : ℝ)) hc hlo
    (by simpa only [valid,mem_filter,mem_univ,true_and] using hl) htotal
    (fun x hx => comp_bounds hp h3 _ _ _ _ (hxne x hx))
  obtain ⟨rR,hrw,hrb⟩ := normalized_marginal ν (valid b) hS hν (fun x => ∑ y, μ.weight (y,x))
    (fun x => ((TraceMixing.completions (-(b 0)) (-(b 1)) (-(x 0)) (-(x 1))).card : ℝ)) hc hlo
    (by simpa only [valid,mem_filter,mem_univ,true_and] using hr) (by rw [sum_comm]; exact htotal)
    (fun x hx => comp_bounds hp h3 _ _ _ _ (neg_injective.ne (hxne x hx)))
  refine ⟨rL,rR,⟨?_,?_⟩,fun x => hratio ▸ ⟨hlb x,hrb x⟩⟩
  · intro f
    unfold FiniteLaw.expect
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro x _
    change (∑ y, μ.weight (x,y) * f x) = _
    rw [← sum_mul, hlw, mul_assoc]
  · intro f
    unfold FiniteLaw.expect
    rw [Fintype.sum_prod_type, sum_comm]
    apply sum_congr rfl
    intro x _
    change (∑ y, μ.weight (y,x) * f x) = _
    rw [← sum_mul, hrw, mul_assoc]

/-- Both folded marginals have densities in the recorded interval relative to
the matching law at the same middle labels. -/
theorem densities (hp : 19 ≤ p) (h3 : p % 4 = 3)
    (hE : (injLabellings (ZMod p) (matchGraph (Fin 2))).Nonempty)
    (hF : (injLabellings (ZMod p) (foldGraph (Fin 2))).Nonempty) (b : Label p)
    (hb : (nuOf (primeLaw p (matchGraph (Fin 2)) hE)).weight b ≠ 0) :
    ∃ rL rR : Label p → ℝ, Cuts.HasMarginalDensities
      (nubOf (primeLaw p (matchGraph (Fin 2)) hE) b)
      (BlockRows.condLaw (primeLaw p (foldGraph (Fin 2)) hF) b) rL rR ∧
      ∀ x, ((rowR₂ p)⁻¹ ≤ rL x ∧ rL x ≤ rowR₂ p) ∧ ((rowR₂ p)⁻¹ ≤ rR x ∧ rR x ≤ rowR₂ p) := by
  have hbF := (primeMid_two p h3 hE hF b).trans_ne hb
  exact densities_from_counts hp h3 hE b hb _ (jointMass_pos hF b hbF)
    (row_weight hF b hbF) (col_weight hF b hbF)

/-- Only the folded correlation remains to build the full two-layer folded row. -/
theorem twoFold_of_corr (i : Fin 33) (hp : 19 ≤ p) (h3 : p % 4 = 3)
    (hE : (injLabellings (ZMod p) (matchGraph (Fin 2))).Nonempty)
    (hF : (injLabellings (ZMod p) (foldGraph (Fin 2))).Nonempty)
    (hc : ∀ ξ, (nuOf (primeLaw p (matchGraph (Fin 2)) hE)).weight ξ ≠ 0 →
      Peyre.maxCorr (BlockRows.condLaw (primeLaw p (foldGraph (Fin 2)) hF) ξ) Prod.fst Prod.snd ≤
        (foldCoeff i .two : ℝ) * (√(p : ℝ))⁻¹) : TwoFold i p hE hF :=
  ⟨hc,densities hp h3 hE hF⟩

end Sarkozy.RecordInduction.MiddleRow.FoldTwo
