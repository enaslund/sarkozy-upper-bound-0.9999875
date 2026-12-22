module

public import Supplement.PhysicalUpperLineDenseMarginals
public import Supplement.PhysicalUpperLineNeumannGate
public import Supplement.PhysicalUpperLineDenseSelected

/-! Three sufficient inequalities on each uncorrected dense component.
Both pointwise density tests run only over feasible eighteen-site labels. -/
@[expose] public section

namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge

open Finset Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.Labellings Sarkozy.F7Repair Sarkozy.Recentering

variable {p : ℕ} [Fact p.Prime] (v : Fin 3) (a : Fin 4) (hp : P3 ≤ p) (hp3 : p%4=3)
    (w : WeilBound (ZMod p)) (hn : (injLabellings (ZMod p) (G (isRL v))).Nonempty)
    (hn₂ : (injLabellings (ZMod p) (fullGraph (isRL v))).Nonempty)

/-- At a physical prime, compare each supported marginal of the raw law to the
old one and bound its conditional operator on the centered invariant space. -/
structure ComponentTests : Prop where
  left : let ν := rawPair v a hp hp3 w hn
    ∀ x ∈ injLabellings (ZMod p) (halfGraph (isRL v)),
      |(oldMarginal hn₂).weight x - mX ν x| ≤ (1/2048)*mX ν x
  right : let ν := rawPair v a hp hp3 w hn
    ∀ z ∈ injLabellings (ZMod p) (halfGraph (isRL v)),
      |(oldMarginal hn₂).weight z - mY ν z| ≤ (1/2048)*mY ν z
  contract : let ν := rawPair v a hp hp3 w hn
    ∀ g ∈ LE.rightSpace ν (oldMarginal hn₂), nrm (resX ν) (condA ν g) ≤ (1/4)*nrm (resY ν) g

/-- The support, joint density domination, residual cap and strict Neumann
gate have all been proved for this sufficient choice of thresholds. -/
noncomputable def ComponentTests.estimates (h : ComponentTests v a hp hp3 w hn hn₂) :
    LE.InvariantEstimates (rawPair v a hp hp3 w hn) (oldMarginal hn₂) := by
  let ν := rawPair v a hp hp3 w hn
  let m := oldMarginal hn₂
  have outside (x : I → ZMod p) (hx : x ∉ injLabellings (ZMod p) (halfGraph (isRL v))) :
      m.weight x = 0 ∧ mX ν x = 0 ∧ mY ν x = 0 := by
    have old := (oldMarginal_pos_iff _ hp w hn₂ x).not.mpr hx
    have raw := raw_marginal_support v a hp hp3 w hn x
    exact ⟨le_antisymm (le_of_not_gt old) (m.nonneg _),
      le_antisymm (le_of_not_gt (raw.1.not.mpr hx)) (mX_nonneg ν _),
      le_antisymm (le_of_not_gt (raw.2.not.mpr hx)) (mY_nonneg ν _)⟩
  refine LE.InvariantEstimates.of_dense256 ν m ?_ ?_ h.contract (raw_pair_density v a hn hp hp3 w)
  · intro x
    by_cases hx : x ∈ injLabellings (ZMod p) (halfGraph (isRL v))
    · exact h.left x hx
    · simp [(outside x hx).1, (outside x hx).2.1]
  · intro z
    by_cases hz : z ∈ injLabellings (ZMod p) (halfGraph (isRL v))
    · exact h.right z hz
    · simp [(outside z hz).1, (outside z hz).2.2]

end Sarkozy.RecordInduction.UpperRepair.DenseMerge

namespace Sarkozy.RecordInduction.Selected.Repair.DenseRecords

open Sarkozy.PartVLaws Sarkozy.RecordInduction.UpperRepair Sarkozy.BlockSpecPaper
open Sarkozy.ComparisonLawPaper Sarkozy.FirstStagePaper

/-- The four LE components and the single EL component use the printed pair
law at each selected prime, with the same old marginal on both tests. -/
def RawTests (w : Target.Weil) (A : LocalInputs) : Prop :=
  let test := fun (b : UpperPrice.UpperBlock) (v : Fin 3) (a : Fin 4) =>
    let hn := upperNe w (upperConfig A b)
    ∀ i, DenseMerge.ComponentTests v a (prime_ge_P3 b i) (blockPrimes_mod_ge _ i).1 (primeWeil w b i)
      (hn.one _ _ i) (hn.two _ _ i)
  (∀ b a, test b 0 a) ∧ (∀ b, test b 2 0)

noncomputable def RawTests.corrections {w : Target.Weil} {A : LocalInputs} (tests : RawTests w A) :
    Corrections w A where
  le b a i := (tests.1 b a i).estimates ..
  el b i := (tests.2 b i).estimates ..

end Sarkozy.RecordInduction.Selected.Repair.DenseRecords
