module

public import Supplement.PhysicalUpperInvariantCoupling
public import Supplement.PhysicalUpperLineDenseOldLaw

/-! The dense physical mixture with both entire old marginals. The input
estimates concern only the uncorrected prime pairs. The construction supplies
the potentials, positivity, query support and square-affine symmetry. -/
@[expose] public section

namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge

open Finset Sarkozy.Labellings Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.UpperComparison Sarkozy.F7Repair Rename

def componentWeights (v : Fin 3) : FiniteLaw (Fin 4) where
  weight a := weight v a
  nonneg a := by exact_mod_cast (weights v).2 a
  total := by exact_mod_cast (weights v).1

variable {p : ℕ} [Fact p.Prime] (v : Fin 3) (hp : P3 ≤ p) (hp3 : p%4=3)
  (w : WeilBound (ZMod p)) (hn : (injLabellings (ZMod p) (G (isRL v))).Nonempty)
  (hn₂ : (injLabellings (ZMod p) (fullGraph (isRL v))).Nonempty)

/-- The remaining correction estimates are explicit density, contraction,
and scalar gates on the normalized raw pair and the actual old marginal. -/
abbrev ComponentEstimates :=
  ∀ a : Fin 4, LE.InvariantEstimates (rawPair v a hp hp3 w hn) (oldMarginal hn₂)

variable (D : ComponentEstimates v hp hp3 w hn hn₂)

noncomputable def correctedComponent (a : Fin 4) :=
  Classical.choice ((D a).exists_invariant_coupling)

noncomputable def correctedMixture :=
  FiniteLaw.mixture (componentWeights v) fun a => (correctedComponent v hp hp3 w hn hn₂ D a).law

theorem correctedMixture_marginals (x : I → ZMod p) :
    mX (correctedMixture v hp hp3 w hn hn₂ D) x = (oldMarginal hn₂).weight x ∧
    mY (correctedMixture v hp hp3 w hn hn₂ D) x = (oldMarginal hn₂).weight x := by
  let Q := correctedComponent v hp hp3 w hn hn₂ D
  let ω := componentWeights v
  have l (a : Fin 4) : ∑ z, (Q a).law.weight (x,z) = (oldMarginal hn₂).weight x := (Q a).left x
  have r (a : Fin 4) : ∑ z, (Q a).law.weight (z,x) = (oldMarginal hn₂).weight x := (Q a).right x
  constructor
  · change ∑ z, ∑ a, ω.weight a * (Q a).law.weight (x,z) = _
    rw [sum_comm]
    simp only [←mul_sum,l,←sum_mul,ω.total,one_mul]
  · change ∑ z, ∑ a, ω.weight a * (Q a).law.weight (z,x) = _
    rw [sum_comm]
    simp only [←mul_sum,r,←sum_mul,ω.total,one_mul]

theorem correctedMixture_affine (b c : ZMod p) (hb : quadraticChar (ZMod p) b = 1) (x y : I → ZMod p) :
    (correctedMixture v hp hp3 w hn hn₂ D).weight (LE.squareAffine b hb c x,LE.squareAffine b hb c y) =
    (correctedMixture v hp hp3 w hn hn₂ D).weight (x,y) := by
  unfold correctedMixture
  change (∑ a, (componentWeights v).weight a * (correctedComponent v hp hp3 w hn hn₂ D a).law.weight _) =
    ∑ a, (componentWeights v).weight a * (correctedComponent v hp hp3 w hn hn₂ D a).law.weight _
  apply sum_congr rfl
  intro a _
  apply congrArg (fun t : ℝ => (componentWeights v).weight a*t)
  let σ : LE.PairSymmetry (rawPair v a hp hp3 w hn) (oldMarginal hn₂) := {
    left := LE.squareAffine b hb c
    right := LE.squareAffine b hb c
    pair := rawPair_affine b c hb
    old_left := oldMarginal_affine hn₂ b c hb
    old_right := oldMarginal_affine hn₂ b c hb }
  exact (correctedComponent v hp hp3 w hn hn₂ D a).invariant σ x y

theorem correctedMixture_queries (φ : pattern (LineSwap.state (isRL v))) (hc : upperFate (ordinary _ φ)=.changed)
    {x y : I → ZMod p} (h : (correctedMixture v hp hp3 w hn hn₂ D).weight (x,y) ≠ 0)
    {i j : I} {k : Chamber}
    (hi : endAt _ φ false k = vertex (isRL v) i 0) (hj : endAt _ φ true k = vertex (isRL v) j 1) :
    quadraticChar (ZMod p) (y j - x i) = 1 := by
  by_contra failed
  apply h
  change (∑ a, (componentWeights v).weight a*(correctedComponent v hp hp3 w hn hn₂ D a).law.weight (x,y)) = 0
  apply sum_eq_zero
  intro a _
  let Q := correctedComponent v hp hp3 w hn hn₂ D a
  have zero : (rawPair v a hp hp3 w hn).weight (x,y) = 0 := by
    by_contra nz
    exact failed (rawPair_query φ hc nz hi hj)
  obtain ⟨f,g,_,_,repr⟩ := Q.additive
  change _ * Q.law.weight (x,y) = 0
  rw [repr,zero,zero_mul,mul_zero]

end Sarkozy.RecordInduction.UpperRepair.DenseMerge
