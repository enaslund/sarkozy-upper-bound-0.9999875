module

public import Supplement.PhysicalUpperStrictMarginal
public import Sarkozy.TailCorr.MatchingE

/-! The normalized finite law of the six strict SS factors and its full
two marginals, relative to uniform injective nine-label halves (§26). -/
@[expose] public section

namespace Sarkozy.RecordInduction.UpperRepair.Nine.Strict

open Finset

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

noncomputable def indicator (φ : Pattern) (x y : Half F) : ℕ := by
  classical exact if Gate φ x y then 1 else 0

private noncomputable def factor (a b : F) : ℤ :=
  1 + quadraticChar F (b-a) - if b = a then 1 else 0

private theorem factor_eq (a b : F) :
    factor a b = if quadraticChar F (b-a) = 1 then 2 else 0 := by
  by_cases h : b = a
  · simp [factor,h]
  · rcases quadraticChar_dichotomy (sub_ne_zero.mpr h) with hc | hc <;> simp [factor,h,hc]

private theorem query_card : ∀ φ : Pattern, (querySet φ).card = 6 := by decide +kernel

/-- The manuscript's product of six strict characters has constant
weight 64 on every accepted pair and zero elsewhere. -/
theorem strict_product (φ : Pattern) (x y : Half F) :
    (∏ q ∈ querySet φ, (1 + quadraticChar F (y q.2 - x q.1) -
      (if y q.2 = x q.1 then 1 else 0))) = 64 * (indicator φ x y : ℤ) := by
  classical
  change (∏ q ∈ querySet φ, factor (x q.1) (y q.2)) = _
  by_cases h : Gate φ x y
  · simp only [indicator, ite_eq_left h, Nat.cast_one, mul_one]
    calc _ = ∏ _ ∈ querySet φ, (2 : ℤ) :=
          prod_congr rfl fun q hq => by rw [factor_eq,ite_eq_left (h q hq)]
         _ = 64 := by rw [prod_const,query_card]; decide
  · obtain ⟨q,hq,hbad⟩ : ∃ q ∈ querySet φ, quadraticChar F (y q.2 - x q.1) ≠ 1 := by
      simpa only [Gate,not_forall,exists_prop] using h
    simp only [indicator,ite_eq_right h,Nat.cast_zero,mul_zero]
    exact prod_eq_zero hq (by rw [factor_eq,ite_eq_right hbad])

theorem mass_row (φ : Pattern) (x : Half F) :
    mass true φ x = ∑ y, indicator φ x y := by
  classical simp only [mass, ↓reduceIte, Finset.card_filter, indicator]

theorem mass_column (φ : Pattern) (x : Half F) :
    mass false φ x = ∑ y, indicator φ y x := by
  classical simp only [mass, Bool.false_eq_true, ↓reduceIte, Finset.card_filter, indicator]

/-- The total number of accepted ordered pairs of injective nine-tuples. -/
noncomputable def pairCount (φ : Pattern) : ℕ := ∑ x : Half F, mass true φ x

private theorem triple_pos (out : Bool) (a : Fin 3 ↪ F)
    (hF : ringChar F ≠ 2) (h3 : Fintype.card F % 4 = 3) (hs : 166 ≤ Fintype.card F) :
    0 < targetCount out (a 0) (a 1) (a 2) := by
  let k : ℤ := ((Fintype.card F : ℤ) - 3) / 4
  let t : ℤ := (neighbors out (a 0) ∩ neighbors out (a 1) ∩ neighbors out (a 2)).card
  have he : (targetCount out (a 0) (a 1) (a 2) : ℤ) = k^3 - (3*k-2)*t :=
    paley_target_count out hF h3 _ _ _ (a.injective.ne (by decide))
      (a.injective.ne (by decide)) (a.injective.ne (by decide))
  have hk : 40 ≤ k := by dsimp [k]; omega
  have htp : t ≤ (Fintype.card F : ℤ) := by
    dsimp only [t]
    exact_mod_cast card_le_univ (neighbors out (a 0) ∩ neighbors out (a 1) ∩ neighbors out (a 2))
  have ht : t ≤ 5*k := by dsimp [k]; omega
  have hbound := mul_nonneg (show 0 ≤ 3*k-2 by omega) (sub_nonneg.mpr ht)
  have hpos : 0 < k^2*(k-15) := mul_pos (sq_pos_of_pos (by omega)) (by omega)
  exact_mod_cast (show (0 : ℤ) < targetCount out (a 0) (a 1) (a 2) by rw [he]; nlinarith)

theorem pairCount_pos (φ : Pattern) (hF : ringChar F ≠ 2) (h3 : Fintype.card F % 4 = 3)
    (hs : 166 ≤ Fintype.card F) : 0 < pairCount (F := F) φ := by
  have nh : 0 < Fintype.card (Half F) := by
    rw [Fintype.card_embedding_eq, Nat.descFactorial_pos]
    simpa [Position] using (show 9 ≤ Fintype.card F by omega)
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp nh
  apply lt_of_lt_of_le (b := mass true φ x) _ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ x))
  rw [mass_eq]
  exact Nat.mul_pos (triple_pos true _ hF h3 hs) (Nat.descFactorial_pos.mpr (by omega))

noncomputable def pairWeight (φ : Pattern) (x y : Half F) : ℝ :=
  (indicator φ x y : ℝ) / (pairCount (F := F) φ : ℝ)

noncomputable def marginalWeight (out : Bool) (φ : Pattern) (x : Half F) : ℝ :=
  (mass out φ x : ℝ) / (pairCount (F := F) φ : ℝ)

theorem sum_pair_row (φ : Pattern) (x : Half F) :
    (∑ y, pairWeight φ x y) = marginalWeight true φ x := by
  rw [marginalWeight, mass_row, Nat.cast_sum, Finset.sum_div]
  rfl

theorem sum_pair_column (φ : Pattern) (y : Half F) :
    (∑ x, pairWeight φ x y) = marginalWeight false φ y := by
  rw [marginalWeight, mass_column, Nat.cast_sum, Finset.sum_div]
  rfl

/-- Conditioning the independent uniform halves by the six strict
factors gives the uniform probability on the accepted ordered pairs. -/
noncomputable def law (φ : Pattern) (hF : ringChar F ≠ 2) (h3 : Fintype.card F % 4 = 3)
    (hs : 166 ≤ Fintype.card F) : FiniteLaw (Half F × Half F) where
  weight z := pairWeight φ z.1 z.2
  nonneg z := by unfold pairWeight; positivity
  total := by
    rw [Fintype.sum_prod_type]
    simp_rw [sum_pair_row]
    have hz : (pairCount (F := F) φ : ℝ) ≠ 0 := by exact_mod_cast (pairCount_pos φ hF h3 hs).ne'
    simp only [marginalWeight, ← Finset.sum_div, ← Nat.cast_sum]
    exact div_self hz

noncomputable def productWeight (φ : Pattern) (x y : Half F) : ℝ :=
  ((∏ q ∈ querySet φ, (1 + quadraticChar F (y q.2 - x q.1) -
    (if y q.2 = x q.1 then 1 else 0)) : ℤ) : ℝ)

private theorem productWeight_eq (φ : Pattern) (x y : Half F) :
    productWeight φ x y = 64 * (indicator φ x y : ℝ) := by
  unfold productWeight
  exact_mod_cast strict_product φ x y

/-- On independent uniform halves the base atom weights are constant.
This is the exact normalized six-factor density on the ordered pair. -/
theorem law_weight_eq_normalized_product (φ : Pattern) (x y : Half F)
    (hF : ringChar F ≠ 2) (h3 : Fintype.card F % 4 = 3) (hs : 166 ≤ Fintype.card F) :
    (law φ hF h3 hs).weight (x,y) =
      productWeight φ x y / (∑ u : Half F, ∑ v : Half F, productWeight φ u v) := by
  have hsum : (∑ u : Half F, ∑ v : Half F, productWeight φ u v) =
      64 * (pairCount (F := F) φ : ℝ) := by
    simp only [productWeight_eq, ← mul_sum, ← Nat.cast_sum, ← mass_row, pairCount]
  rw [hsum,productWeight_eq,mul_div_mul_left _ _ (by norm_num : (64 : ℝ) ≠ 0)]
  rfl

theorem law_marginals (φ : Pattern) (x : Half F) (hF : ringChar F ≠ 2)
    (h3 : Fintype.card F % 4 = 3) (hs : 166 ≤ Fintype.card F) :
    ((law φ hF h3 hs).map Prod.fst).weight x = marginalWeight true φ x ∧
    ((law φ hF h3 hs).map Prod.snd).weight x = marginalWeight false φ x := by
  classical
  constructor
  · change (∑ z : Half F × Half F, if z.1 = x then pairWeight φ z.1 z.2 else 0) = _
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simpa using sum_pair_row φ x
  · change (∑ z : Half F × Half F, if z.2 = x then pairWeight φ z.1 z.2 else 0) = _
    rw [Fintype.sum_prod_type]
    simpa using sum_pair_column φ x

theorem marginal_ratio (out₁ out₂ : Bool) (φ : Pattern) (x y : Half F)
    (hF : ringChar F ≠ 2) (h3 : Fintype.card F % 4 = 3) (hs : 166 ≤ Fintype.card F) :
    marginalWeight out₁ φ x ≤ (1 + 13 / (Fintype.card F : ℝ)) * marginalWeight out₂ φ y := by
  unfold marginalWeight
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (mass_ratio _ _ _ _ _ _ hF h3 hs) (Nat.cast_nonneg _)

private theorem marginal_total (out : Bool) (φ : Pattern) (hF : ringChar F ≠ 2)
    (h3 : Fintype.card F % 4 = 3) (hs : 166 ≤ Fintype.card F) :
    ∑ x : Half F, marginalWeight out φ x = 1 := by
  cases out
  · simpa only [fun x => (law_marginals φ x hF h3 hs).2] using ((law φ hF h3 hs).map Prod.snd).total
  · simpa only [fun x => (law_marginals φ x hF h3 hs).1] using ((law φ hF h3 hs).map Prod.fst).total

/-- The density of either full marginal relative to the uniform half law. -/
noncomputable def marginalDensity (out : Bool) (φ : Pattern) (x : Half F) : ℝ :=
  Fintype.card (Half F) * marginalWeight out φ x

theorem marginal_density_bounds (out : Bool) (φ : Pattern) (x : Half F)
    (hF : ringChar F ≠ 2) (h3 : Fintype.card F % 4 = 3) (hs : 166 ≤ Fintype.card F) :
    let R : ℝ := 1 + 13 / (Fintype.card F : ℝ)
    R⁻¹ ≤ marginalDensity out φ x ∧ marginalDensity out φ x ≤ R := by
  let R : ℝ := 1 + 13 / (Fintype.card F : ℝ)
  have hR : 0 < R := by dsimp [R]; positivity
  have lo := Finset.sum_le_sum (s := univ) fun (y : Half F) _ =>
    marginal_ratio out out φ y x hF h3 hs
  have hi := Finset.sum_le_sum (s := univ) fun (y : Half F) _ =>
    marginal_ratio out out φ x y hF h3 hs
  simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum, marginal_total out φ hF h3 hs,
    mul_one] at lo hi
  change R⁻¹ ≤ _ ∧ _ ≤ R
  refine ⟨?_,hi⟩
  rw [← one_div, div_le_iff₀ hR]
  simpa only [marginalDensity,R,mul_assoc,mul_comm (marginalWeight out φ x)] using lo

open Sarkozy.PartV Sarkozy.Labellings

abbrev GraphPosition := Fin 3 × Fin 3 × Fin 1

def graphPosition : GraphPosition ≃ Position where
  toFun p := (p.1,p.2.1)
  invFun p := (p.1,p.2,0)
  left_inv := by
    rintro ⟨a,b,c⟩
    exact congrArg (fun j : Fin 1 => (a,b,j)) (Subsingleton.elim _ _)
  right_inv _ := rfl

theorem graph_support (g : GraphPosition → F) :
    g ∈ injLabellings F (fieldGraph .E .E (Fin 1)) ↔ Function.Injective g :=
  TailCorr.mem_inj_noEdge _ (TailCorr.fieldGraph_EE_noEdge (Fin 1)) g

/-- The nine-tuple coordinates enumerate precisely the labelled support
of the physical one-layer EE graph underlying an SS half. -/
noncomputable def graphHalf : Half F ≃ ↥(injLabellings F (fieldGraph .E .E (Fin 1))) where
  toFun x := ⟨fun p => x (graphPosition p),
    (graph_support _).2 (x.injective.comp graphPosition.injective)⟩
  invFun g := ⟨fun p => g.val (graphPosition.symm p),
    ((graph_support _).1 g.property).comp graphPosition.symm.injective⟩
  left_inv x := by
    ext p
    exact congrArg x (graphPosition.apply_symm_apply p)
  right_inv g := by
    apply Subtype.ext
    funext p
    exact congrArg g.val (graphPosition.symm_apply_apply p)

theorem graph_half_weight (hne : (injLabellings F (fieldGraph .E .E (Fin 1))).Nonempty)
    (x : Half F) :
    (graphLaw (fieldGraph .E .E (Fin 1)) hne).weight (graphHalf x).val =
      (Fintype.card (Half F) : ℝ)⁻¹ := by
  let s := injLabellings F (fieldGraph .E .E (Fin 1))
  have hc : s.card = Fintype.card (Half F) := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr graphHalf.symm
  change (if (graphHalf x).val ∈ s then 1 / (s.card : ℝ) else 0) = _
  rw [ite_eq_left (graphHalf x).property,hc,one_div]

theorem marginal_weight_eq_density_mul_graph (out : Bool) (φ : Pattern) (x : Half F)
    (hne : (injLabellings F (fieldGraph .E .E (Fin 1))).Nonempty) :
    marginalWeight out φ x = marginalDensity out φ x *
      (graphLaw (fieldGraph .E .E (Fin 1)) hne).weight (graphHalf x).val := by
  have : Nonempty (Half F) := ⟨x⟩
  have hn : (Fintype.card (Half F) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [graph_half_weight, marginalDensity]
  field_simp

end Sarkozy.RecordInduction.UpperRepair.Nine.Strict
