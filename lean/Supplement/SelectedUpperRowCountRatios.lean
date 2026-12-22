module

public import Supplement.SelectedUpperRowReversal
public import Sarkozy.JointRows.MarginalRatio

/-! Passing ratios of physical extension counts to normalized restriction
densities, including the conditional left marginal in the upper row gate. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.RowCounts

open Finset Sarkozy.Labellings Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.BlockRows
  Sarkozy.FiveType Sarkozy.JointRows
variable {W Y : Type} [Fintype W] [DecidableEq W] [Fintype Y] [DecidableEq Y]
variable {p : ℕ} [Fact p.Prime]

def CountRatio (G : OrientedGraph W) (A : Finset W) (p : ℕ) [Fact p.Prime] (r : ℝ) : Prop :=
  ∀ x x' : W → ZMod p, Feasible (ZMod p) G A x → Feasible (ZMod p) G A x' →
    (extCount G A x:ℝ) ≤ r*(extCount G A x':ℝ)

/-- A ratio for every feasible pair, before the law is normalized. Points with
an infeasible read have zero weight. -/
private theorem restrictions (G : OrientedGraph W) (hn : (injLabellings (ZMod p) G).Nonempty)
    {A : Finset W} {read : (W → ZMod p) → Y} {lift : Y → W → ZMod p}
    (hr : ReadsSet A read lift) {r : ℝ} (h : CountRatio G A p r) :
    let μ := (graphLaw G hn).map read
    (∀ y, ¬Feasible (ZMod p) G A (lift y) → μ.weight y = 0) ∧
    ∀ y z, Feasible (ZMod p) G A (lift y) → Feasible (ZMod p) G A (lift z) →
      μ.weight y ≤ r*μ.weight z := by
  intro μ
  have w y : μ.weight y = (extCount G A (lift y):ℝ)/(injLabellings (ZMod p) G).card :=
    graphLaw_map_weight_extCount G hn hr y
  constructor
  · intro y hy
    have h0 : extCount G A (lift y) = 0 := by
      by_contra hn
      exact hy (feasible_of_extCount_ne_zero G hn)
    rw [w,h0,Nat.cast_zero,zero_div]
  · intro y z hy hz
    rw [w,w,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (h _ _ hy hz) (Nat.cast_nonneg _)

/-- The factors for the two graph laws multiply. This also gives a
relative bound between two observed pairs at fixed middle labels. -/
theorem cross (G₁ G₂ : OrientedGraph W) (h₁ : (injLabellings (ZMod p) G₁).Nonempty)
    (h₂ : (injLabellings (ZMod p) G₂).Nonempty) {A : Finset W}
    {read : (W → ZMod p) → Y} {lift : Y → W → ZMod p} (hr : ReadsSet A read lift)
    (hf : ∀ x, Feasible (ZMod p) G₁ A x ↔ Feasible (ZMod p) G₂ A x)
    {r₁ r₂ : ℝ} (h₀ : 0 ≤ r₁) (h₀' : 0 ≤ r₂) (hc : CountRatio G₁ A p r₁) (hc' : CountRatio G₂ A p r₂) :
    let μ := (graphLaw G₁ h₁).map read
    let ν := (graphLaw G₂ h₂).map read
    ∀ y z, μ.weight y*ν.weight z ≤ (r₁*r₂)*(μ.weight z*ν.weight y) := by
  intro μ ν y z
  obtain ⟨off₁,rc₁⟩ := restrictions G₁ h₁ hr hc
  obtain ⟨off₂,rc₂⟩ := restrictions G₂ h₂ hr hc'
  by_cases hy : Feasible (ZMod p) G₁ A (lift y)
  · by_cases hz : Feasible (ZMod p) G₂ A (lift z)
    · exact (mul_le_mul (rc₁ y z hy ((hf _).mpr hz)) (rc₂ z y hz ((hf _).mp hy)) (ν.nonneg z)
        (mul_nonneg h₀ (μ.nonneg z))).trans_eq (by ring)
    · rw [show ν.weight z=0 from off₂ _ hz,mul_zero]
      exact mul_nonneg (mul_nonneg h₀ h₀') (mul_nonneg (μ.nonneg _) (ν.nonneg _))
  · rw [show μ.weight y=0 from off₁ _ hy,zero_mul]
    exact mul_nonneg (mul_nonneg h₀ h₀') (mul_nonneg (μ.nonneg _) (ν.nonneg _))

omit [DecidableEq Y] in
theorem mass_bounds (μ ν : FiniteLaw Y) {r : ℝ} (hr : 0 < r)
    (h : ∀ y z, μ.weight y*ν.weight z ≤ r*(μ.weight z*ν.weight y)) (b : Y) (hb : ν.weight b ≠ 0) :
    r⁻¹ ≤ μ.weight b/ν.weight b ∧ μ.weight b/ν.weight b ≤ r := by
  have hn := lt_of_le_of_ne (ν.nonneg _) hb.symm
  have hup := sum_le_sum (fun z (_ : z ∈ univ) => h b z)
  have hlo := sum_le_sum (fun y (_ : y ∈ univ) => h y b)
  simp only [←mul_sum,←sum_mul,μ.total,ν.total,mul_one,one_mul] at hup hlo
  constructor
  · rw [le_div_iff₀ hn,inv_mul_eq_div,div_le_iff₀ hr]; linarith only [hlo]
  · exact (div_le_iff₀ hn).mpr hup

/-- A relative comparison of the observed-pair weights controls the
centered marginal in L² after dividing by the actual fold mass. -/
theorem marginal_norm {X : Type} [Fintype X] [DecidableEq X] (E F : FiniteLaw (Fin 3 → X))
    (hs : GamSupported E F) (b : X) (hb : (nuOf E).weight b ≠ 0) (hm : 0 < midDens E F b)
    {r : ℝ} (hr : 1 ≤ r)
    (h : ∀ x y, (gamOf F).weight ![x,b]*(gamOf E).weight ![y,b] ≤
      r*((gamOf F).weight ![y,b]*(gamOf E).weight ![x,b])) :
    nrm (nubOf E b) (fun x => kone (nubOf E b) (foldUnit E F b) x-1) ≤ r-1 := by
  let μ := nubOf E b
  let K := kernelOf E F b
  let k := kone μ K
  have pos (x : X) (hx : μ.weight x ≠ 0) : 0 < (gamOf E).weight ![x,b] := by
    rw [gamOf_weight E ![x,b]]
    exact mul_pos (lt_of_le_of_ne ((nuOf E).nonneg b) hb.symm) (lt_of_le_of_ne (μ.nonneg x) hx.symm)
  have ratio (x y : X) (hx : μ.weight x ≠ 0) (hy : μ.weight y ≠ 0) : k x ≤ r*k y := by
    change kone _ _ _ ≤ r*kone _ _ _
    rw [kone_fold E F hs hb hx,kone_fold E F hs hb hy,←mul_div_assoc,div_le_div_iff₀ (pos x hx) (pos y hy)]
    exact (h x y).trans_eq (by ring)
  have he : μ.expect k = midDens E F b := (kf_one_one μ K).symm
  have kn (x : X) : kone μ (foldUnit E F b) x = k x/midDens E F b := by
    unfold kone foldUnit
    simp only [←mul_div_assoc,←sum_div]
    rfl
  apply nrm_le_of_abs_le _ _ (sub_nonneg.mpr hr)
  intro x hx
  change |kone μ (foldUnit E F b) x-1| ≤ _
  rw [kn]
  apply abs_sub_one_le hr
  · exact dens1_lower_of_ratio μ K (zero_lt_one.trans_le hr) hm x (fun y hy => ratio y x hy hx)
  · rw [div_le_iff₀ hm,←he,←FiniteLaw.expect_const_mul,←μ.expect_const (k x)]
    apply sum_le_sum
    intro y _
    by_cases hy : μ.weight y = 0
    · simp [hy]
    · exact mul_le_mul_of_nonneg_left (ratio x y hx hy) (μ.nonneg _)

end Sarkozy.RecordInduction.UpperPrime.RowCounts
