module

public import Supplement.PhysicalUpperSoftNinePhysicalStars
public import Supplement.PhysicalUpperSoftNineFrameSlope
public import Supplement.PhysicalUpperSoftNineFrameRowsDD
public import Supplement.PhysicalUpperSoftNineFrameRowsDS
public import Supplement.PhysicalUpperSoftNineFrameRowsSD

/-! Fully priced physical, centered star differences for §26a. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars
open Finset Sarkozy.SpectralC Sarkozy.SpectralD.StarMatrix Sarkozy.Labellings Sarkozy.UpperComparison
open scoped BigOperators

theorem physical_gamma {p : ℕ} [Fact p.Prime] (hp : 2^47≤p) (k : Fin 3) (φ : Pat (st k))
    (hc : upperFate (ordinary (st k) φ)=.changed) :
    Frame.Γ p k (dictionary (old k) (new φ)) ≤ 1+(Frame.frameSlope k:ℝ)*rp p := by
  apply Frame.gamma_le_of_rows hp k _ (filter_subset _ _)
  fin_cases k
  · exact Frame.rowsDD φ hc
  · exact Frame.rowsDS φ hc
  · exact Frame.rowsSD φ hc

/-- The row-sum synthesis slopes are 122 (DD), 133 (DS) and 54 (SD). This
bound includes the Gram of every physical singleton and every occurring higher
star, on centered arbitrary functions of the complete graph labels. -/
theorem physical_star_prices {p : ℕ} [Fact p.Prime] {k : Fin 3} (hp : 2^47≤p) (h3 : p%4=3)
    (w : WeilBound (ZMod p)) (hn : (injLabellings (ZMod p) (G k (Fin 1))).Nonempty) (φ : Pat (st k))
    (hc : upperFate (ordinary (st k) φ)=.changed) (g f : (I → ZMod p) → ℂ) :
    let μ := (halfLaw hn).weight
    let V := fun t : (I → ZMod p) → ℂ => Real.sqrt (∑ x,μ x*‖t x‖^2)
    let K := difference (p:=p) (old k) (new φ)
    let γ := 1+(Frame.frameSlope k:ℝ)*rp p
    ‖symBil μ (cent μ g) K (cent μ f)‖ ≤ rp p*(cap k false:ℝ)*γ*V g*V f ∧
    ‖skewBil μ (cent μ g) K (cent μ f)‖ ≤ rp p*(cap k true:ℝ)*γ*V g*V f := by
  dsimp only
  have old := physical_signed_stars hp h3 w hn φ hc g f
  have bound := physical_gamma hp k φ hc
  obtain ⟨hs,ha⟩ := old
  constructor
  · apply hs.trans
    gcongr
    exact mul_nonneg (Frame.radius hp).1 (by exact_mod_cast (cap_pos k false).le)
  · apply ha.trans
    gcongr
    exact mul_nonneg (Frame.radius hp).1 (by exact_mod_cast (cap_pos k true).le)

end Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars
