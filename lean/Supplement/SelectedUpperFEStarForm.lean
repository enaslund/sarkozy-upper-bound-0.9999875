module

public import Supplement.SelectedUpperFEStarKernel
public import Supplement.SelectedUpperFECompression

/-! Centred physical FE22 forms on the full Euclidean realization, including
coordinates on which the finite half law has weight zero. -/
@[expose] public section

namespace Sarkozy.RecordInduction.UpperPrime.FE

open Finset Sarkozy.SpectralC Sarkozy.SpectralD Sarkozy.SpectralD.StarMatrix Sarkozy.Labellings
open scoped BigOperators InnerProductSpace ComplexConjugate
variable {p : ℕ} [Fact p.Prime]

theorem star_form (hp : 2^46 ≤ p) (hp3 : p%4=3) (hW : WeilBound (ZMod p))
    (hne : (injLabellings (ZMod p) D.G).Nonempty) (v : Space p)
    (hv : ⟪Spectral.cutOne D hne,v⟫_ℝ=0) :
    |⟪v,Spectral.starOp D hne v⟫_ℝ| ≤ rp p * (2414215/1000000) * (1+180*rp p)*‖v‖^2 := by
  let μ := D.halfLaw hne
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
    rw [Spectral.cutOne,Spectral.inner_l2Map_left] at hv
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
  have hbil : (⟪v,Spectral.starOp D hne v⟫_ℝ:ℂ) = bil μ.weight f (Spectral.starKer D) f := by
    rw [Spectral.starOp,Spectral.inner_kernelOp]
    unfold bil
    dsimp only [f]
    simp only [Complex.conj_ofReal]
    push_cast
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    norm_cast
    change _ = μ.weight x * μ.weight y * g x * Spectral.starKer D x y * g y
    calc _ = (√(μ.weight x)*v.ofLp x) * (√(μ.weight y)*v.ofLp y) * Spectral.starKer D x y := by ring
         _ = _ := by rw [←hrow,←hrow]; ring
  have h := Frame.star_bilinear hp hp3 hW hne f f
  change ‖bil μ.weight (cent μ.weight f) (Spectral.starKer D) (cent μ.weight f)‖ ≤ _ at h
  rw [hc,←hbil,Complex.norm_real,Real.norm_eq_abs] at h
  have h0 : 0 ≤ ∑ x, μ.weight x * ‖f x‖^2 := sum_nonneg fun x _ => mul_nonneg (μ.nonneg x) (sq_nonneg _)
  have hr : 0 ≤ rp p := by unfold rp; positivity
  refine h.trans ?_
  rw [mul_assoc _ (√_) (√_),Real.mul_self_sqrt h0]
  exact mul_le_mul_of_nonneg_left hE (by positivity)

/-- Lower bound for the full normalizing mass, retaining the order of the
collision and star terms at the selected anchors. -/
theorem lower_normalizer (hp : 2^46 ≤ p) (hW : WeilBound (ZMod p)) (h4 : Extraction.FourCycleBound p)
    (hne : (injLabellings (ZMod p) D.G).Nonempty) : (999999999/1000000000:ℝ) ≤ Cx.Z0 D hne := by
  let u := Spectral.cutOne D hne
  have hu : ‖u‖=1 := Spectral.norm_cutOne D hne
  have he := err_form hp hW h4 hne u u
  rw [hu,one_mul,mul_one] at he
  have h := Cx.inner_K0_one D hne
  rw [one_K0 hp hne,inner_add_right,inner_smul_right,real_inner_self_eq_norm_sq,
    Spectral.norm_cutOne,one_pow,mul_one] at h
  have hn : (70368744177664:ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : 0 < (p:ℝ) := by linarith
  have hfee : 9916/(p:ℝ) ≤ 1/1000000000 := (div_le_iff₀ hp0).mpr (by linarith)
  dsimp only [u] at he
  rw [← show 2*(4608/(p:ℝ))+700/p = 9916/p by ring] at hfee
  linarith only [h,hfee,(abs_le.mp (starMean_bound (p:=p))).1,(abs_le.mp he).1]

end Sarkozy.RecordInduction.UpperPrime.FE
