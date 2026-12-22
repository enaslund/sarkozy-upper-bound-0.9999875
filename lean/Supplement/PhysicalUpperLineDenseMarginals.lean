module

public import Supplement.PhysicalUpperLineDenseSupport

/-! Uniform domination by the actual marginals of each raw dense component.
The deliberately coarse bound uses strict completions of a pinned half. -/
@[expose] public section

namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge

open Finset Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.PartVRecords Sarkozy.Labellings Sarkozy.F7Repair

variable {p : ℕ} [Fact p.Prime] (v : Fin 3) (a : Fin 4)
    (hn : (injLabellings (ZMod p) (G (isRL v))).Nonempty)

private noncomputable abbrev H := Hdense (F := ZMod p) (fun i j => (component v a i j : ℝ))
private noncomputable abbrev Z := Zdense (halfLaw hn) (fun i j => (component v a i j : ℝ))

private theorem normalizer_upper : Z v a hn ≤ 2^324 := by
  let μ := halfLaw hn
  calc
    Z v a hn ≤ ∑ x, ∑ z, μ.weight x * μ.weight z * (2^324) := by
      exact sum_le_sum fun x _ => sum_le_sum fun z _ =>
        mul_le_mul_of_nonneg_left (component_upper v a x z) (mul_nonneg (μ.nonneg x) (μ.nonneg z))
    _ = 2^324 := by simp only [←sum_mul, ←mul_sum, μ.total, mul_one, one_mul]

variable (hp : P3 ≤ p) (hp3 : p % 4 = 3) (w : WeilBound (ZMod p))

include hp hp3 w in
private theorem marginal_mass (k : Fin 2) {x : I → ZMod p}
    (hx : x ∈ injLabellings (ZMod p) (halfGraph (isRL v))) :
    1/2^396 ≤ ∑ z, (halfLaw hn).weight z * (if k=0 then H v a x z else H v a z x) := by
  let Hk z := if k=0 then H v a x z else H v a z x
  let T := injLabellings (ZMod p) (halfGraph (isRL v))
  obtain ⟨S,count,good⟩ := component_completions v a k hp hp3 w hx
  have hT : (0:ℝ) < T.card := Nat.cast_pos.mpr (card_pos.mpr (chart_nonempty hn))
  have card : (T.card : ℝ) ≤ (p : ℝ)^18 := by
    exact_mod_cast (by simpa [I, ZMod.card, Fintype.card_fun] using card_le_univ T : T.card ≤ p^18)
  have quotient : (T.card : ℝ) / 2^396 ≤ S.card := calc
    _ ≤ (p : ℝ)^18 / 2^396 := div_le_div_of_nonneg_right card (by positivity)
    _ ≤ S.card := by simpa only [div_pow, ←pow_mul] using count
  calc
    1/2^396 ≤ (S.card : ℝ) / T.card := (le_div_iff₀ hT).mpr (by simpa only [one_div,div_eq_mul_inv,one_mul,mul_comm] using quotient)
    _ = ∑ _ ∈ S, (1/T.card : ℝ) := by simp [div_eq_mul_inv]
    _ ≤ ∑ z ∈ S, (halfLaw hn).weight z * Hk z := by
      apply sum_le_sum
      intro z hz
      have weight : (halfLaw hn).weight z = 1/T.card := ite_eq_left (good z hz).1
      rw [weight]
      exact le_mul_of_one_le_right (by positivity) (good z hz).2
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg (subset_univ S)
      intro z _ _
      exact mul_nonneg ((halfLaw hn).nonneg z) (by
        dsimp only [Hk]
        split <;> exact component_nonneg v a _ _)

private theorem marginal_lower (x : I → ZMod p) :
    let ν := rawPair v a hp hp3 w hn
    (halfLaw hn).weight x ≤ (2^396 * Z v a hn) * mX ν x ∧
    (halfLaw hn).weight x ≤ (2^396 * Z v a hn) * mY ν x := by
  let μ := halfLaw hn
  let ν := rawPair v a hp hp3 w hn
  have hZ := component_normalizer_pos v a hp hp3 w hn
  have scale : 0 ≤ 2^396 * Z v a hn := mul_nonneg (by positivity) hZ.le
  by_cases hx : x ∈ injLabellings (ZMod p) (halfGraph (isRL v))
  · have L := marginal_mass v a hn hp hp3 w 0 hx
    have R := marginal_mass v a hn hp hp3 w 1 hx
    change (1:ℝ)/2^396 ≤ ∑ z, μ.weight z * H v a x z at L
    change (1:ℝ)/2^396 ≤ ∑ z, μ.weight z * H v a z x at R
    have left : Z v a hn * mX ν x = μ.weight x * ∑ z, μ.weight z * H v a x z := by
      rw [mX,mul_sum,mul_sum]
      apply sum_congr rfl
      intro z _
      change Z v a hn * (μ.weight x * μ.weight z * (H v a x z / Z v a hn)) = _
      field_simp [show Z v a hn ≠ 0 from hZ.ne']
    have right : Z v a hn * mY ν x = μ.weight x * ∑ z, μ.weight z * H v a z x := by
      rw [mY,mul_sum,mul_sum]
      apply sum_congr rfl
      intro z _
      change Z v a hn * (μ.weight z * μ.weight x * (H v a z x / Z v a hn)) = _
      field_simp [show Z v a hn ≠ 0 from hZ.ne']
    change μ.weight x ≤ _ * mX ν x ∧ μ.weight x ≤ _ * mY ν x
    rw [mul_assoc,mul_assoc,left,right]
    have pay {t : ℝ} (ht : 1/2^396 ≤ t) : μ.weight x ≤ 2^396*(μ.weight x*t) := calc
      _ = 2^396 * (μ.weight x*(1/2^396)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (μ.nonneg _)) (by positivity)
    exact ⟨pay L,pay R⟩
  · have hz : μ.weight x = 0 := ite_eq_right hx
    change μ.weight x ≤ _ * mX ν x ∧ μ.weight x ≤ _ * mY ν x
    rw [hz]
    exact ⟨mul_nonneg scale (mX_nonneg _ _),mul_nonneg scale (mY_nonneg _ _)⟩

/-- The raw joint density relative to its own marginal product is at most
`(2^720)^2` for every upper prime and every one of the physical components. -/
theorem raw_pair_density (x z : I → ZMod p) :
    let ν := rawPair v a hp hp3 w hn
    ν.weight (x,z) ≤ ((2:ℝ)^720)^2 * mX ν x * mY ν z := by
  let μ := halfLaw hn
  let ν := rawPair v a hp hp3 w hn
  let Z0 := Z v a hn
  let C : ℝ := 2^396
  let B : ℝ := 2^324
  have hZ : 0 < Z0 := component_normalizer_pos v a hp hp3 w hn
  have zup : Z0 ≤ B := normalizer_upper v a hn
  have c0 : 0 ≤ C := by positivity
  have b0 : 0 ≤ B := by positivity
  have hx := (marginal_lower v a hn hp hp3 w x).1
  have hz := (marginal_lower v a hn hp hp3 w z).2
  have both := mul_le_mul hx hz (μ.nonneg _) (mul_nonneg (mul_nonneg c0 hZ.le) (mX_nonneg _ _))
  have hkernel : H v a x z / Z0 ≤ B / Z0 := div_le_div_of_nonneg_right (component_upper v a x z) hZ.le
  change μ.weight x * μ.weight z * (H v a x z / Z0) ≤ _
  calc
    _ ≤ (C*Z0*mX ν x) * (C*Z0*mY ν z) * (B/Z0) :=
      mul_le_mul both hkernel (div_nonneg (component_nonneg v a x z) hZ.le)
        (mul_nonneg (mul_nonneg (mul_nonneg c0 hZ.le) (mX_nonneg _ _))
          (mul_nonneg (mul_nonneg c0 hZ.le) (mY_nonneg _ _)))
    _ = (C*B) * (C*Z0) * mX ν x * mY ν z := by field_simp
    _ ≤ (C*B)^2 * mX ν x * mY ν z := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left zup c0) (mul_nonneg c0 b0))
        (mX_nonneg ν x)) (mY_nonneg ν z)
    _ = _ := by dsimp only [C,B]; rw [←pow_add]

end Sarkozy.RecordInduction.UpperRepair.DenseMerge
