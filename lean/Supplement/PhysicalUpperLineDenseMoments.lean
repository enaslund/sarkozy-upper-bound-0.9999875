module

public import Supplement.PhysicalUpperLineDenseDisjoint

/-! Sufficient first and second moment bounds for the raw physical character
kernel under the old one-half reference law. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge

open Finset Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.PartVRecords Sarkozy.Labellings Sarkozy.F7Repair

variable {p : ℕ} [Fact p.Prime] (v : Fin 3) (a : Fin 4)
    (hn : (injLabellings (ZMod p) (G (isRL v))).Nonempty)

noncomputable abbrev rawKernel :=
  Hdense (F := ZMod p) (fun i j => (component v a i j : ℝ))

noncomputable abbrev rawNormalizer :=
  Zdense (halfLaw hn) (fun i j => (component v a i j : ℝ))

/-- The two-step comparison uses only common-half expectations. All three
pointwise moment bounds are on the exact feasible charts. -/
structure MomentBounds (massLo rowHi mixedLo : ℝ) : Prop where
  mass : massLo ≤ rawNormalizer v a hn
  left : ∀ x ∈ injLabellings (ZMod p) (halfGraph (isRL v)),
    (halfLaw hn).expect (rawKernel v a x) ≤ rowHi
  right : ∀ z ∈ injLabellings (ZMod p) (halfGraph (isRL v)),
    (halfLaw hn).expect (fun x => rawKernel v a x z) ≤ rowHi
  mixed : ∀ z ∈ injLabellings (ZMod p) (halfGraph (isRL v)),
    ∀ t ∈ injLabellings (ZMod p) (halfGraph (isRL v)), (∀ i j, z i ≠ t j) →
      mixedLo ≤ (halfLaw hn).expect (fun x => rawKernel v a x z * rawKernel v a x t)

abbrev HalfMoments := MomentBounds v a hn (999/1000) (1001/1000) (999/1000)

abbrev SelectedHalfMoments := MomentBounds v a hn (9997/10000) (10003/10000) (99/100)

variable (hp : P3 ≤ p) (hp3 : p % 4 = 3) (w : WeilBound (ZMod p))

private theorem scaled_marginals (x : I → ZMod p) :
    let ν := rawPair v a hp hp3 w hn
    let μ := halfLaw hn
    let Z := rawNormalizer v a hn
    Z*mX ν x = μ.weight x*μ.expect (rawKernel v a x) ∧
    Z*mY ν x = μ.weight x*μ.expect (fun y => rawKernel v a y x) := by
  let μ := halfLaw hn
  let Z := rawNormalizer v a hn
  have hZ : Z ≠ 0 := (component_normalizer_pos v a hp hp3 w hn).ne'
  constructor
  · rw [mX,FiniteLaw.expect,mul_sum,mul_sum]
    apply sum_congr rfl
    intro y _
    change Z*(μ.weight x*μ.weight y*(rawKernel v a x y/Z)) = _
    field_simp
    dsimp only [μ]
    ring
  · rw [mY,FiniteLaw.expect,mul_sum,mul_sum]
    apply sum_congr rfl
    intro y _
    change Z*(μ.weight y*μ.weight x*(rawKernel v a y x/Z)) = _
    field_simp
    dsimp only [μ]
    ring

/-- A two-step minorization for disjoint physical halves. The density in its
denominator is the actual left marginal, including the raw normalizer. -/
theorem MomentBounds.disjoint_lower {M U L : ℝ} (h : MomentBounds v a hn M U L)
    (hU : 0 < U) (hL : 0 ≤ L) (gate : (63/64)*U^3 ≤ M*L) :
    let ν := rawPair v a hp hp3 w hn
    ∀ z t : SY ν, (∀ i j, z.1 i ≠ t.1 j) →
      63/64*(resY ν).weight z*(resY ν).weight t ≤ twoStep ν z t := by
  let μ := halfLaw hn
  let ν := rawPair v a hp hp3 w hn
  let K := rawKernel (p := p) v a
  let Z := rawNormalizer v a hn
  have hZ : 0 < Z := component_normalizer_pos v a hp hp3 w hn
  have rightmem (j : SY ν) := (raw_marginal_support v a hp hp3 w hn j.1).2.mp (resY_pos ν j)
  have leftmem (i : SX ν) := (raw_marginal_support v a hp hp3 w hn i.1).1.mp (resX_pos ν i)
  change ∀ z t : SY ν, (∀ i j, z.1 i ≠ t.1 j) → 63/64*(resY ν).weight z*(resY ν).weight t ≤ twoStep ν z t
  intro z t disjoint
  have upper (j : SY ν) : Z*(resY ν).weight j ≤ μ.weight j.1*U := by
    change Z*mY ν j.1 ≤ _
    rw [(scaled_marginals v a hn hp hp3 w j.1).2]
    exact mul_le_mul_of_nonneg_left (h.right _ (rightmem j)) (μ.nonneg _)
  have pairwise (i : SX ν) : μ.weight i.1*(K i.1 z.1*K i.1 t.1)*(μ.weight z.1*μ.weight t.1) ≤
      (Z*U)*(ν.weight (i.1,z.1)*ν.weight (i.1,t.1)/mX ν i.1) := by
    have pos : 0 < mX ν i.1 := resX_pos ν i
    have left : mX ν i.1 ≤ μ.weight i.1*U/Z := by
      apply (le_div_iff₀ hZ).mpr
      rw [mul_comm, (scaled_marginals v a hn hp hp3 w i.1).1]
      exact mul_le_mul_of_nonneg_left (h.left _ (leftmem i)) (μ.nonneg _)
    have hk : 0 ≤ μ.weight i.1*(K i.1 z.1*K i.1 t.1)*(μ.weight z.1*μ.weight t.1) :=
      mul_nonneg (mul_nonneg (μ.nonneg _) (mul_nonneg (component_nonneg ..) (component_nonneg ..)))
        (mul_nonneg (μ.nonneg _) (μ.nonneg _))
    rw [←mul_div_assoc, le_div_iff₀ pos]
    apply (mul_le_mul_of_nonneg_left left hk).trans_eq
    change _ = Z*U*((μ.weight i.1*μ.weight z.1*(K i.1 z.1/Z))*(μ.weight i.1*μ.weight t.1*(K i.1 t.1/Z)))
    field_simp
  have absent (i : I → ZMod p) (hi : mX ν i=0) : μ.weight i=0 := by
    by_contra ne
    have mem := (graphLaw_weight_ne_zero _ _ _).mp ne
    have pos := (raw_marginal_support v a hp hp3 w hn i).1.mpr mem
    exact pos.ne' hi
  have cross : L*(μ.weight z.1*μ.weight t.1) ≤ (Z*U)*twoStep ν z t := by
    have mixed := h.mixed _ (rightmem z) _ (rightmem t) disjoint
    apply (mul_le_mul_of_nonneg_right mixed (mul_nonneg (μ.nonneg _) (μ.nonneg _))).trans
    change (∑ i, μ.weight i*(K i z.1*K i t.1))*(μ.weight z.1*μ.weight t.1) ≤ _
    rw [←sum_SX ν _ (fun i hi => by rw [absent i hi,zero_mul]),sum_mul,twoStep,mul_sum]
    exact sum_le_sum fun i _ => pairwise i
  let d := (resY ν).weight z*(resY ν).weight t
  have hd : 0 ≤ d := mul_nonneg ((resY ν).nonneg _) ((resY ν).nonneg _)
  have product : Z^2*d ≤ (μ.weight z.1*μ.weight t.1)*U^2 := by
    have bound := mul_le_mul (upper z) (upper t) (mul_nonneg hZ.le ((resY ν).nonneg _))
      (mul_nonneg (μ.nonneg _) hU.le)
    dsimp only [d]; nlinarith only [bound]
  have rel : Z*L*d ≤ U^3*twoStep ν z t := by
    apply (mul_le_mul_iff_right₀ hZ).mp
    nlinarith only [mul_le_mul_of_nonneg_left product hL,
      mul_le_mul_of_nonneg_right cross (sq_nonneg U)]
  have low : M*L*d ≤ U^3*twoStep ν z t :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h.mass hL) hd).trans rel
  change 63/64*(resY ν).weight z*(resY ν).weight t ≤ _
  rw [mul_assoc]
  change 63/64*d ≤ _
  apply (mul_le_mul_iff_right₀ (pow_pos hU 3)).mp
  calc U^3 * (63/64*d) = (63/64*U^3)*d := by ring
       _ ≤ _ := (mul_le_mul_of_nonneg_right gate hd).trans low

theorem HalfMoments.disjoint_lower (h : HalfMoments v a hn) :
    let ν := rawPair v a hp hp3 w hn
    ∀ z t : SY ν, (∀ i j, z.1 i ≠ t.1 j) →
      63/64*(resY ν).weight z*(resY ν).weight t ≤ twoStep ν z t :=
  MomentBounds.disjoint_lower v a hn hp hp3 w h (by norm_num) (by norm_num) (by norm_num)

theorem SelectedHalfMoments.disjoint_lower (h : SelectedHalfMoments v a hn) :
    let ν := rawPair v a hp hp3 w hn
    ∀ z t : SY ν, (∀ i j, z.1 i ≠ t.1 j) →
      63/64*(resY ν).weight z*(resY ν).weight t ≤ twoStep ν z t :=
  MomentBounds.disjoint_lower v a hn hp hp3 w h (by norm_num) (by norm_num) (by norm_num)

end Sarkozy.RecordInduction.UpperRepair.DenseMerge
