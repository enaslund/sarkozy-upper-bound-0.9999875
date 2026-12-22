module

public import Supplement.SelectedUpperRootHistoricalMidpointFrame
public import Supplement.SelectedUpperRootFrameKernel

/-! The sharper signed root star forms for the physical half measures. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.RootFrame.MidpointFrame
open Finset Sarkozy.SpectralC Sarkozy.SpectralD Sarkozy.SpectralD.StarMatrix Sarkozy.Labellings
open scoped BigOperators InnerProductSpace ComplexConjugate
variable (c : Cut) {p : ℕ} [Fact p.Prime]

theorem star_bilinear (hp : 2^46 ≤ p) (hp3 : p%4=3) (hW : Labellings.WeilBound (ZMod p))
    (hne : (Labellings.injLabellings (ZMod p) (physical c).G).Nonempty)
    (g f : ((Site c) → ZMod p) → ℂ) :
    ‖bil ((physical c).halfLaw hne).weight (cent ((physical c).halfLaw hne).weight g) (Spectral.starKer (physical c))
      (cent ((physical c).halfLaw hne).weight f)‖ ≤
      rp p * (raw c:ℝ) * (1+(feature c:ℝ)*rp p) *
      √(∑ x, ((physical c).halfLaw hne).weight x * ‖g x‖^2) *
      √(∑ x, ((physical c).halfLaw hne).weight x * ‖f x‖^2) := by
  have hker : Spectral.starKer (p:=p) (physical c) = starPart (sign c p) (left c p) (right c p) (pairs c) :=
    funext fun x => funext fun y => star_kernel c x y
  rw [hker]
  obtain ⟨h0,h1,hinv,_⟩ := graphWeight_hyps (physical c).halfGraph ((physical c).half_nonempty hne)
  have hr : 0 ≤ rp p := by unfold rp; positivity
  apply starPart_norm_le (by omega) hp3 _ h0 h1 hinv _ _ _ _ ((Rat.cast_nonneg (K:=ℝ)).mpr (raw_nonneg c)) (by positivity)
    (matrix c p hp3) _ g f
  intro h hh
  simp only [featKer_eq_features]
  exact synthesis c hp hp3 hW hne h hh

theorem star_form (hp : 2^46 ≤ p) (hp3 : p%4=3) (hW : WeilBound (ZMod p))
    (hne : (injLabellings (ZMod p) (physical c).G).Nonempty) (v : EuclideanSpace ℝ (Site c → ZMod p))
    (hv : ⟪Spectral.cutOne (physical c) hne,v⟫_ℝ=0) :
    |⟪v,Spectral.starOp (physical c) hne v⟫_ℝ| ≤ rp p * (raw c:ℝ) * (1+(feature c:ℝ)*rp p)*‖v‖^2 := by
  let μ := (physical c).halfLaw hne
  let g := fun x => v.ofLp x / Real.sqrt (μ.weight x)
  let f := fun x => (g x:ℂ)
  have hrow (x) : μ.weight x * g x = Real.sqrt (μ.weight x) * v.ofLp x := by
    by_cases h0 : μ.weight x = 0
    · simp [h0]
    · have hs : √(μ.weight x) ≠ 0 := (Real.sqrt_pos.mpr ((μ.nonneg x).lt_of_ne (Ne.symm h0))).ne'
      dsimp only [g]
      field_simp
      rw [Real.sq_sqrt (μ.nonneg x)]
      ring
  have hf0 : muE μ.weight f = 0 := by
    change ⟪InfluenceGlue.l2Map μ (fun _ => 1),v⟫_ℝ=0 at hv
    rw [Spectral.inner_l2Map_left] at hv
    simp only [mul_one] at hv
    unfold muE
    dsimp only [f]
    norm_cast
    simpa only [hrow] using hv
  have hc : cent μ.weight f = f := by funext x; simp [cent,hf0]
  have hE : ∑ x, μ.weight x * ‖f x‖^2 ≤ ‖v‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    apply sum_le_sum
    intro x _
    simp only [f,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    by_cases h0 : μ.weight x=0
    · simp only [h0,zero_mul]; exact sq_nonneg _
    · dsimp only [g]
      rw [div_pow,Real.sq_sqrt (μ.nonneg x)]
      field_simp
      exact le_refl _
  have hbil : (⟪v,Spectral.starOp (physical c) hne v⟫_ℝ:ℂ) = bil μ.weight f (Spectral.starKer (physical c)) f := by
    change (⟪v,Spectral.kernelOp μ (Spectral.starKer (physical c)) v⟫_ℝ:ℂ) = _
    rw [Spectral.inner_kernelOp]
    unfold bil
    dsimp only [f]
    simp only [Complex.conj_ofReal]
    push_cast
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    norm_cast
    change _ = μ.weight x * μ.weight y * g x * Spectral.starKer (physical c) x y * g y
    calc _ = (√(μ.weight x)*v.ofLp x) * (√(μ.weight y)*v.ofLp y) * Spectral.starKer (physical c) x y := by ring
         _ = _ := by rw [←hrow,←hrow]; ring
  have h := star_bilinear c hp hp3 hW hne f f
  change ‖bil μ.weight (cent μ.weight f) (Spectral.starKer (physical c)) (cent μ.weight f)‖ ≤ _ at h
  rw [hc,←hbil,Complex.norm_real,Real.norm_eq_abs] at h
  have h0 : 0 ≤ ∑ x, μ.weight x * ‖f x‖^2 := sum_nonneg fun x _ => mul_nonneg (μ.nonneg x) (sq_nonneg _)
  have hr : 0 ≤ rp p := by unfold rp; positivity
  refine h.trans ?_
  rw [mul_assoc _ (√_) (√_),Real.mul_self_sqrt h0]
  have hrp : 0 ≤ (raw c:ℝ) := (Rat.cast_nonneg (K:=ℝ)).mpr (raw_nonneg c)
  exact mul_le_mul_of_nonneg_left hE (by positivity)

end Sarkozy.RecordInduction.UpperPrime.RootFrame.MidpointFrame
