module

public import Supplement.SelectedMiddleRootPaley
public import Sarkozy.SignedDecomp.CompTools

/-! The intersections of the nine coincidence strata of the F21 half graph.
Both half labels are injective. Two distinct coincidences can consequently
pin two different coordinates of the other half in only 36 ordered ways. -/

@[expose] public section

namespace Sarkozy.RecordInduction.VerifiedFold

open Sarkozy
open Finset Sarkozy.SignedComponents Sarkozy.PrimeGram Sarkozy.MiddleRecords
  Sarkozy.NormBoundsPaper4 Sarkozy.SignedDecomp

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
local notation "pF" => (Fintype.card F : ℝ)

private abbrev Pin := Fin 3 × Fin 3
private def orderedPins : Finset (Pin × Pin) :=
  univ.filter fun z => z.1.1 ≠ z.2.1 ∧ z.1.2 ≠ z.2.2
private theorem orderedPins_card : orderedPins.card = 36 := by decide +kernel

private def hits (x y : Fin 3 → F) : Finset Pin := univ.filter fun a => x a.1 = y a.2

private noncomputable def pairCount (x y : Fin 3 → F) : ℝ :=
  ∑ z ∈ orderedPins, if x z.1.1 = y z.1.2 ∧ x z.2.1 = y z.2.2 then 1 else 0

omit [Field F] [Fintype F] in
private theorem coF_eq_hits (x y : Fin 3 → F) : coF x y = ((hits x y).card : ℝ) := by
  simp only [coF, hits, ← Fintype.sum_prod_type', Nat.cast_sum, card_filter, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

omit [Field F] [Fintype F] in
private theorem pairCount_eq {x y : Fin 3 → F} (hx : Function.Injective x) (hy : Function.Injective y) :
    pairCount x y = (((hits x y).offDiag.card : ℕ) : ℝ) := by
  have he : (hits x y).offDiag = orderedPins.filter
      (fun z => x z.1.1 = y z.1.2 ∧ x z.2.1 = y z.2.2) := by
    ext ⟨⟨i,j⟩,k,l⟩
    simp only [mem_offDiag, hits, orderedPins, mem_filter, mem_univ, true_and, ne_eq,
      Prod.mk.injEq]
    constructor
    · rintro ⟨hij,hkl,hneq⟩
      refine ⟨⟨fun he => ?_, fun he => ?_⟩,hij,hkl⟩
      · exact hneq ⟨he, hy (hij.symm.trans ((congrArg x he).trans hkl))⟩
      · exact hneq ⟨hx (hij.trans ((congrArg y he).trans hkl.symm)), he⟩
    · rintro ⟨⟨hik,_⟩,hij,hkl⟩
      exact ⟨hij,hkl,fun he => hik he.1⟩
  rw [he, card_filter]
  simp only [pairCount, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

private theorem excess_le_pairs {x y : Fin 3 → F} (hx : HF x) (hy : HF y) :
    2 * (coF x y - (1 - Icr x y)) ≤ pairCount x y := by
  rw [coF_eq_hits, pairCount_eq hx.1 hy.1, offDiag_card]
  let n := (hits x y).card
  by_cases hn : n = 0
  · have hnc : ∀ i j, x i ≠ y j := by
      intro i j h
      have := card_pos.mpr (show (hits x y).Nonempty from ⟨(i,j), by simp [hits,h]⟩)
      omega
    simp only [Icr, ite_eq_left hnc]
    change 2 * ((n : ℝ) - (1-1)) ≤ ((n*n-n : ℕ) : ℝ)
    simp [hn]
  · have hnc : ¬∀ i j, x i ≠ y j := by
      obtain ⟨⟨i,j⟩,h⟩ := card_pos.mp (Nat.pos_of_ne_zero hn)
      have hij : x i = y j := (mem_filter.mp h).2
      exact fun h => h i j hij
    rw [Icr,ite_eq_right hnc,sub_zero]
    change 2 * ((n : ℝ) - 1) ≤ ((n*n-n : ℕ) : ℝ)
    have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    rw [Nat.cast_sub (Nat.le_mul_of_pos_right n hn1),Nat.cast_mul]
    rcases eq_or_lt_of_le hn1 with h | h
    · norm_num [← h]
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ n-1) (by linarith : (0 : ℝ) ≤ n-2)]

private theorem twoPins_sum {j k : Fin 3} (hjk : j ≠ k) (a b : F) :
    ∑ y : Fin 3 → F, (if a = y j ∧ b = y k then (1 : ℝ) else 0) = pF := by
  let G (y : Fin 3 → F) : ℝ := if a = y j ∧ b = y k then 1 else 0
  have hi (y : Fin 3 → F) : ∑ t : F, G (Function.update y j t) = if y k = b then 1 else 0 := by
    by_cases h : y k = b
    · simp [G,Function.update_of_ne hjk.symm,h]
    · simp [G,Function.update_of_ne hjk.symm,h, ne_comm.mp h]
  have h := sum_update j G
  rw [sum_congr rfl fun y _ => hi y, fibre_count k b] at h
  change ∑ y, G y = pF
  apply mul_left_cancel₀ (show pF ≠ 0 by exact_mod_cast Fintype.card_ne_zero)
  rw [← h,pow_two]

private theorem pairCount_row (x : Fin 3 → F) : ∑ y, pairCount x y = 36 * pF := by
  unfold pairCount
  rw [sum_comm]
  have h (z) (hz : z ∈ orderedPins) := twoPins_sum (mem_filter.mp hz).2.2 (x z.1.1) (x z.2.1)
  simp only [sum_congr rfl h, sum_const, orderedPins_card, nsmul_eq_mul, Nat.cast_ofNat]

/-- The sum of the nine single-coincidence kernels counts a meeting once for each coincident pair. -/
noncomputable def collisionSingles (x y : Fin 3 → F) : ℝ :=
  coF x y * ((1 + PrimeGram.chA x y) * (1 + PrimeGram.chB x y))

/-- Excess from counting coincident pairs separately instead of taking their union. -/
noncomputable def collisionOverlap (x y : Fin 3 → F) : ℝ := collisionSingles x y - Crem x y

private theorem overlap_eq (x y : Fin 3 → F) :
    collisionOverlap x y = (coF x y - (1 - Icr x y)) *
      ((1 + PrimeGram.chA x y) * (1 + PrimeGram.chB x y)) := by
  unfold collisionOverlap collisionSingles Crem
  ring

private theorem charFactor (x y : Fin 3 → F) :
    0 ≤ (1 + PrimeGram.chA x y) * (1 + PrimeGram.chB x y) ∧
      (1 + PrimeGram.chA x y) * (1 + PrimeGram.chB x y) ≤ 4 := by
  have hA := abs_le.mp (abs_chi_le (F := F) (y 2 - x 0))
  have hB := abs_le.mp (abs_chi_le (F := F) (x 2 - y 0))
  unfold PrimeGram.chA PrimeGram.chB
  constructor
  · exact mul_nonneg (by linarith) (by linarith)
  · calc _ ≤ (2 : ℝ) * 2 := mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
         _ = 4 := by norm_num

private theorem overlap_nonneg (x y : Fin 3 → F) : 0 ≤ collisionOverlap x y := by
  rw [overlap_eq]
  exact mul_nonneg (sub_nonneg.mpr (one_sub_Icr_le x y)) (charFactor x y).1

private theorem overlap_symm (x y : Fin 3 → F) : collisionOverlap x y = collisionOverlap y x := by
  have hc : coF x y = coF y x := by
    unfold coF
    rw [sum_comm]
    simp only [eq_comm]
  have he : (∀ i j, x i ≠ y j) ↔ (∀ i j, y i ≠ x j) :=
    ⟨fun h i j => (h j i).symm,fun h i j => (h j i).symm⟩
  rw [overlap_eq, overlap_eq, hc]
  simp only [Icr, he, PrimeGram.chA, PrimeGram.chB]
  ring

private theorem supported_overlap_le (x y : Fin 3 → F) :
    hfI x * hfI y * collisionOverlap x y ≤ 2 * pairCount x y := by
  have hp : 0 ≤ pairCount x y := sum_nonneg fun z _ => by split_ifs <;> norm_num
  by_cases hx : HF x <;> by_cases hy : HF y
  · simp only [hfI, ite_eq_left hx, ite_eq_left hy, one_mul, overlap_eq]
    have h := mul_le_mul_of_nonneg_left (charFactor x y).2 (sub_nonneg.mpr (one_sub_Icr_le x y))
    linarith [excess_le_pairs hx hy]
  all_goals simp [hfI,hx,hy]; linarith

/-- The raw row sum of the excess between the nine single strata and the collision union. -/
theorem collisionOverlap_row (x : Fin 3 → F) :
    ∑ y, hfI x * hfI y * collisionOverlap x y ≤ 72 * pF := by
  calc _ ≤ ∑ y, 2 * pairCount x y := sum_le_sum fun y _ => supported_overlap_le x y
       _ = _ := by rw [← mul_sum,pairCount_row]; ring

/-- Schur bound for the overlap error on the actual uniform fold-half law. -/
theorem collisionOverlap_form (hR : ringChar F ≠ 2) (h19 : 19 ≤ Fintype.card F)
    (f g : (Fin 3 → F) → ℝ) :
    |E2 collisionOverlap f g| ≤ (72 * pF / Hcard (F := F)) *
      (√(Enu (fun x => f x ^ 2)) * √(Enu (fun x => g x ^ 2))) := by
  have hH := PrimeGram.Hcard_pos (F := F) hR h19
  let K (x y : Fin 3 → F) := hfI x * hfI y * collisionOverlap x y
  have hK (x y) : 0 ≤ K x y :=
    mul_nonneg (mul_nonneg (hfI_nonneg' x) (hfI_nonneg' y)) (overlap_nonneg x y)
  have hrow (x) : ∑ y, |K x y| ≤ 72 * pF := by
    simp only [abs_of_nonneg (hK _ _)]
    exact collisionOverlap_row x
  have hcol (y) : ∑ x, |K x y| ≤ 72 * pF := by
    refine le_trans (le_of_eq (sum_congr rfl fun x _ => ?_)) (hrow y)
    congr 1
    change hfI x * hfI y * collisionOverlap x y = hfI y * hfI x * collisionOverlap y x
    rw [overlap_symm x y,mul_comm (hfI x) (hfI y)]
  have hs := schur_bound K (by positivity) hrow hcol (fun x => hfI x * f x) (fun y => hfI y * g y)
  have hsq (u : (Fin 3 → F) → ℝ) :
      (∑ x, (hfI x * u x)^2) = Hcard (F := F) * Enu (fun x => u x^2) := by
    rw [Enu,←sum_div, mul_div_cancel₀ _ hH.ne']
    exact sum_congr rfl fun x _ => by rw [mul_pow, sq (hfI x), hfI_sq]
  rw [hsq f,hsq g,Real.sqrt_mul hH.le, Real.sqrt_mul hH.le] at hs
  have he : E2 collisionOverlap f g = (∑ x, ∑ y, (hfI x * f x) * K x y * (hfI y * g y)) /
      Hcard (F := F)^2 := by
    unfold E2
    rw [sum_div]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_div]
    refine sum_congr rfl fun y _ => ?_
    by_cases hx : HF x <;> by_cases hy : HF y <;> simp [K,hfI,hx,hy]
    all_goals ring
  rw [he,abs_div,abs_of_pos (pow_pos hH 2),div_le_iff₀ (pow_pos hH 2)]
  refine hs.trans (le_of_eq ?_)
  calc _ = 72*pF * ((√(Hcard (F := F)))^2 *
             (√(Enu (fun x => f x^2)) * √(Enu (fun x => g x^2)))) := by ring
       _ = _ := by rw [Real.sq_sqrt hH.le]; field_simp

/-- The overlap satisfies the price reserved for it in the published collision constant. -/
theorem collisionOverlap_budget (hR : ringChar F ≠ 2) (h19 : 19 ≤ Fintype.card F)
    (f g : (Fin 3 → F) → ℝ) :
    |E2 collisionOverlap f g| ≤ (288 / (pF * (pF-1))) *
      (√(Enu (fun x => f x ^ 2)) * √(Enu (fun x => g x ^ 2))) := by
  refine (collisionOverlap_form hR h19 f g).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have hp19 : (19 : ℝ) ≤ pF := by exact_mod_cast h19
  have hp : 0 < pF := by linarith
  have h1 : 0 < pF-1 := by linarith
  have h2 : 0 < pF-2 := by linarith
  rw [SignedEstimates.Hcard_eq hR]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (by positivity : 0 ≤ pF*(pF-1)) (by linarith : 0 ≤ pF-4)]

open Sarkozy.Labellings Sarkozy.PartV Sarkozy.SignedEstimates

/-- Bound under the physical half marginal in the same normalization as the sharp collision input. -/
theorem collisionOverlap_actual (hne : (injLabellings F (foldGraph (Fin 2))).Nonempty)
    (hR : ringChar F ≠ 2) (h3 : Fintype.card F % 4 = 3) (h19 : 19 ≤ Fintype.card F)
    (f g : (Fin 3 → F) → ℝ) :
    |E2 collisionOverlap f g| ≤ (288 / (pF*(pF-1)) / (1-e0 pF)) *
      (√(mip (m0 hne).weight f f) * √(mip (m0 hne).weight g g)) := by
  have he : 0 < 1 - e0 pF := sub_pos.mpr (PrimeGram.e0_lt_one (F := F) h19)
  have hp19 : (19 : ℝ) ≤ pF := by exact_mod_cast h19
  have h1 : 0 < pF-1 := by linarith
  have hn (u : (Fin 3 → F) → ℝ) : √(Enu (fun x => u x ^2)) ≤
      √(mip (m0 hne).weight u u) / √(1-e0 pF) := by
    have h := Real.sqrt_le_sqrt (Enu_sq hne hR h3 h19 u)
    rwa [Real.sqrt_div (mip_self_nonneg (m0 hne).nonneg u)] at h
  refine (collisionOverlap_budget hR h19 f g).trans ?_
  calc _ ≤ (288 / (pF*(pF-1))) * ((√(mip (m0 hne).weight f f) / √(1-e0 pF)) *
          (√(mip (m0 hne).weight g g) / √(1-e0 pF))) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul (hn f) (hn g) (Real.sqrt_nonneg _) (by positivity)
       _ = _ := by rw [div_mul_div_comm, Real.mul_self_sqrt he.le]; ring

end Sarkozy.RecordInduction.VerifiedFold
