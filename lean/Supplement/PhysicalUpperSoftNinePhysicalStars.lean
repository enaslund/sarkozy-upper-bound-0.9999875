module

public import Supplement.PhysicalUpperSoftNineVerified
public import Supplement.PhysicalUpperSoftNineFrame
public import Supplement.PhysicalUpperSoftNineOldNorm

/-! Both centered star-difference estimates for every changed physical DD, DS
and SD record. The synthesis constant is evaluated on its actual graph and
its common old/new dictionary. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars
open Finset Sarkozy.SpectralC Sarkozy.SpectralD.StarMatrix Sarkozy.Labellings Sarkozy.UpperComparison
open scoped BigOperators

theorem physical_signed_stars {p : ℕ} [Fact p.Prime] {k : Fin 3} (hp : 2^47≤p) (h3 : p%4=3)
    (w : WeilBound (ZMod p)) (hn : (injLabellings (ZMod p) (G k (Fin 1))).Nonempty) (φ : Pat (st k))
    (hc : upperFate (ordinary (st k) φ)=.changed) (g f : (I → ZMod p) → ℂ) :
    let μ := (halfLaw hn).weight
    let V := fun t : (I → ZMod p) → ℂ => Real.sqrt (∑ x,μ x*‖t x‖^2)
    let K := difference (p:=p) (old k) (new φ)
    let γ := Frame.Γ p k (dictionary (old k) (new φ))
    ‖symBil μ (cent μ g) K (cent μ f)‖ ≤ rp p*(cap k false:ℝ)*γ*V g*V f ∧
    ‖skewBil μ (cent μ g) K (cent μ f)‖ ≤ rp p*(cap k true:ℝ)*γ*V g*V f :=
  forms hn h3 _ _ (cap_pos k false) (cap_pos k true) (Frame.gamma_nonneg _)
    (changed_checks k φ hc false) (changed_checks k φ hc true)
    (Frame.synthesis hn _ (filter_subset _ _) hp h3 w) g f

end Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars
