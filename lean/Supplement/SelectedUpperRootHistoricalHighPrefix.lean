module

public import Supplement.HistoricalFullFourColumns
public import Supplement.SelectedUpperRootHistoricalHighOperators

/-! Extend the verified four terminal columns to the unrestricted physical
high-prime operators. Only the earlier ordered chunks and their remaining
parity allowances are needed. The suffix charge is its actual high-anchor
charge on the same graph and with the same parity and witness size. -/
@[expose] public section

namespace Sarkozy.HistoricalHigh

open F3Kernel Labellings HistoricalFull HistoricalAssembly HistoricalForest SpectralD
open Supplement.AnchorPrice HistoricalFull.FourColumns

noncomputable def charge (c : Cut) (j : Fin 5) (i : Fin 3) (b : Bool) (os : List LeafOutput) : ℕ :=
  weightSum os (i.val+2) (if b then odd c j else even c j)

def budget (c : Cut) (j : Fin 5) (i : Fin 3) (b : Bool) : ℕ :=
  if b then (entry c j (i.val+2)).oddSum else (entry c j (i.val+2)).evenSum

private theorem outputs_append (G : Consts) (lo : ℕ) (xs ys : List CertificateChunk) :
    chunksOutputs G lo (xs++ys) = chunksOutputs G lo xs ++ chunksOutputs G (chunksLast lo xs) ys := by
  induction xs generalizing lo with
  | nil => rfl
  | cons a xs ih => simp only [List.cons_append,chunksOutputs,chunksLast,ih,List.append_assoc]

/-- The only counts required for the additional five grids are the even and odd
integer prices of the missing prefix, allowing for the existing checked suffix. -/
theorem operator_of_prefix (c : Cut) (j : Fin 5) {mid : ℕ} {prior : List CertificateChunk} {t : Table}
    (v : Verified c 0 mid (remainingMass c) prior t) (ordered : mid ≤ startKey)
    (hbudget : ∀ i b,
      charge c j i b (chunksOutputs (constants c) 0 prior) +
        charge c j i b (chunksOutputs (constants c) mid (suffix c).chunks) ≤ budget c j i b)
    {p : ℕ} [Fact p.Prime] (w : WeilBound (ZMod p)) (h4 : Extraction.FourCycleBound p)
    (hp : anchor j ≤ p) (hne : (injLabellings (ZMod p) (physical c).G).Nonempty) :
    let D := physical c
    let B := polynomial c j (Real.sqrt p)⁻¹
    ‖LinearMap.toContinuousLinearMap (Cx.nsOp D hne)‖ ≤ B ∧
    ‖LinearMap.toContinuousLinearMap (Cx.kernelOpC (D.halfLaw hne).weight
      (Cx.nsKer (p := p) D))‖ ≤ B := by
  let joint := v.append ((suffix c).verified mid (ordered.trans (starts_after c)))
  apply operator c j joint.accepted _ _ w h4 hp hne
  · apply Or.inr
    rw [joint.mass_eq,remainingMass,checked_mass,←graph_mass]
    exact Nat.sub_add_cancel (mass_le_of_restriction _ _)
  · intro i
    rw [outputs_append,v.last]
    have bounds (b : Bool) := hbudget i b
    constructor
    · simpa only [charge,budget,weightSum,List.map_append,List.sum_append,Bool.false_eq_true,ite_false] using bounds false
    · simpa only [charge,budget,weightSum,List.map_append,List.sum_append,ite_true] using bounds true

end Sarkozy.HistoricalHigh
