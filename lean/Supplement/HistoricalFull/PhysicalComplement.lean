module

public import Supplement.HistoricalFull.Physical

/-! Split the actual physical kernel into the terminal-column contribution and
its literal set-theoretic complement. A real norm estimate for the complement
suffices to bound the full operator on both scalar fields. -/

@[expose] public section

namespace Sarkozy.HistoricalFull

open Finset F3Kernel Extraction ExtractionK UpperCapsPaper SpectralD Labellings

noncomputable def complementKernel {V : Type*} {p : ℕ} [Fact p.Prime] (G : Consts) (column : ℕ)
    (e : Fin 36 ≃ V) (sgn : Fin 36 → Fin 36 → ℤ) (x y : V → ZMod p) : ℝ :=
  ∑ S ∈ nonstars (decT G.ET) \ nonstars (restrictedEdges G column),
    ∏ a ∈ S, chiPair sgn a (x ∘ e) (y ∘ e)

private theorem split {V : Type*} {p : ℕ} [Fact p.Prime] (G : Consts) (column : ℕ)
    (e : Fin 36 ≃ V) (sgn : Fin 36 → Fin 36 → ℤ) (x y : V → ZMod p) :
    (∑ S ∈ nonstars (decT G.ET), ∏ a ∈ S, chiPair sgn a (x ∘ e) (y ∘ e)) =
    complementKernel G column e sgn x y + kernel G column e sgn x y := by
  apply Eq.symm
  apply sum_sdiff
  intro S h
  obtain ⟨hs,hn⟩ := mem_nonstars.mp h
  exact mem_nonstars.mpr ⟨fun a ha => (mem_filter.mp (hs ha)).1, hn⟩

theorem LL20_kernel_split {p : ℕ} [Fact p.Prime] (column : ℕ) :
    Cx.nsKer (p := p) Root.LL20 = fun x y =>
      complementKernel LL20 column GraphData.equiv20 GraphData.sign20 x y +
      kernel LL20 column GraphData.equiv20 GraphData.sign20 x y := by
  funext x y
  rw [Cx.nsKer_eq, ← GraphData.cross20_map]
  exact (nonstar_kernel_equiv GraphData.equiv20 _ GraphData.sign20 Root.LL20.sgn
    (fun _ _ => rfl) x y).trans (split _ _ _ _ _ _)

theorem LL22_kernel_split {p : ℕ} [Fact p.Prime] (column : ℕ) :
    Cx.nsKer (p := p) Root.LL22 = fun x y =>
      complementKernel LL22 column GraphData.equiv22 GraphData.sign22 x y +
      kernel LL22 column GraphData.equiv22 GraphData.sign22 x y := by
  funext x y
  rw [Cx.nsKer_eq, ← GraphData.cross22_map]
  exact (nonstar_kernel_equiv GraphData.equiv22 _ GraphData.sign22 Root.LL22.sgn
    (fun _ _ => rfl) x y).trans (split _ _ _ _ _ _)

theorem norm_of_real_remainder {Ω : Type*} [Fintype Ω] (μ : FiniteLaw Ω)
    (whole rest tailKernel : Ω → Ω → ℝ) (h : whole = fun x y => rest x y + tailKernel x y)
    {budget tailBound : ℝ}
    (hr : ‖LinearMap.toContinuousLinearMap (Spectral.kernelOp μ rest)‖ ≤ budget-tailBound)
    (ht : ‖LinearMap.toContinuousLinearMap (Spectral.kernelOp μ tailKernel)‖ ≤ tailBound) :
    ‖LinearMap.toContinuousLinearMap (Spectral.kernelOp μ whole)‖ ≤ budget ∧
    ‖LinearMap.toContinuousLinearMap (Cx.kernelOpC μ.weight whole)‖ ≤ budget := by
  have hsum := add_le_add hr ht
  rw [sub_add_cancel] at hsum
  have hb : 0 ≤ budget := (add_nonneg (norm_nonneg _) (norm_nonneg _)).trans hsum
  have hnorm (v : EuclideanSpace ℝ Ω) : ‖Spectral.kernelOp μ whole v‖ ≤ budget * ‖v‖ := by
    rw [h, Cx.kernelOp_add_ker]
    refine (norm_add_le _ _).trans ?_
    have a := (LinearMap.toContinuousLinearMap (Spectral.kernelOp μ rest)).le_opNorm v
    have b := (LinearMap.toContinuousLinearMap (Spectral.kernelOp μ tailKernel)).le_opNorm v
    exact (add_le_add a b).trans ((add_mul _ _ _).symm.le.trans
      (mul_le_mul_of_nonneg_right hsum (norm_nonneg v)))
  exact ⟨ContinuousLinearMap.opNorm_le_bound _ hb hnorm, ContinuousLinearMap.opNorm_le_bound _ hb
    (kernelOpC_norm_le_of_real μ whole hb hnorm)⟩

end Sarkozy.HistoricalFull
