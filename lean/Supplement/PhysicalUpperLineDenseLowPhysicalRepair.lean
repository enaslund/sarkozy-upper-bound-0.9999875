module

public import Supplement.PhysicalUpperLineDenseLowPotentials
public import Supplement.PhysicalUpperLineDenseSelectedCorrection
public import Supplement.PhysicalUpperLineDenseMixture

/-! Bounds for the exact additive correction of all five physical dense channels.
The sharper rates of any supported marginal comparison can be used directly. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low
open Finset Sarkozy.Labellings Sarkozy.PartV Sarkozy.F7Repair
variable {p : ℕ} [Fact p.Prime] (v : Fin 3) (a : Fin 4) (hp : P3≤p) (h3 : p%4=3)
    (w : WeilBound (ZMod p)) (hn : (injLabellings (ZMod p) (G (isRL v))).Nonempty)
    (hn₂ : (injLabellings (ZMod p) (fullGraph (isRL v))).Nonempty)
    (D : ComponentEstimates v hp h3 w hn hn₂)

theorem component_potentials {U : ℝ} (u0 : 0≤U)
    (relative : let ν := rawPair v a hp h3 w hn
      ∀ t, |(oldMarginal hn₂).weight t-mX ν t|≤U*mX ν t ∧ |(oldMarginal hn₂).weight t-mY ν t|≤U*mY ν t) :
    let ν := rawPair v a hp h3 w hn
    let q := correctedComponent v hp h3 w hn hn₂ D a
    ∃ A B : (I→ZMod p)→ℝ,(∀ x, |A x|≤(47/15)*U) ∧ (∀ y, |B y|≤(32/15)*U) ∧
      ∀ x y, q.law.weight (x,y)=ν.weight (x,y)*(1+A x+B y) := by
  classical
  let ν := rawPair v a hp h3 w hn
  let q := correctedComponent v hp h3 w hn hn₂ D a
  have minor := (selected_half_moments v a hp h3 w hn).disjoint_lower v a hn hp h3 w
  apply bounded_potentials q u0 (fun x=>(relative x).1) (fun y=>(relative y).2)
  intro g mean b pos bound z
  apply sup_contraction ν (fun y t=>∃ i j,y.1 i=t.1 j) _ _ g mean pos bound z
  · intro y
    apply (shared_label_mass v a hp h3 w hn y.1).trans
    have hR : (167*2^40:ℝ)≤p := by exact_mod_cast hp
    apply (div_le_iff₀ (by positivity : (0:ℝ)<p)).mpr
    linarith
  · intro y t ok
    exact minor y t (fun i j e=>ok ⟨i,j,e⟩)

theorem selected_potentials :
    let ν := rawPair v a hp h3 w hn
    let q := correctedComponent v hp h3 w hn hn₂ D a
    ∃ A B : (I→ZMod p)→ℝ,(∀ x, |A x|≤47/15000) ∧ (∀ y, |B y|≤32/15000) ∧
      ∀ x y, q.law.weight (x,y)=ν.weight (x,y)*(1+A x+B y) := by
  have h := component_potentials v a hp h3 w hn hn₂ D (by norm_num : (0:ℝ)≤1/1000)
    (fun t=>selected_raw_deficits v a hp h3 w hn hn₂ t)
  norm_num at h ⊢
  exact h
end Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low
