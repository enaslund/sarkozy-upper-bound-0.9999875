module

public import Supplement.HistoricalFull.Complement

/-! A verified block's six price bins are the coefficients in its physical
operator bound. The restricted kernel uses the original signed edge variables
and the full physical half law of its cut. -/

@[expose] public section

namespace Sarkozy.HistoricalFull

open Finset F3Kernel Extraction ExtractionK HistoricalForest UpperCapsPaper Labellings
open Supplement.AnchorPrice HistoricalAssembly

noncomputable def kernel {V : Type*} {p : ℕ} [Fact p.Prime] (G : Consts) (column : ℕ)
    (e : Fin 36 ≃ V) (sgn : Fin 36 → Fin 36 → ℤ) (x y : V → ZMod p) : ℝ :=
  ∑ S ∈ nonstars (restrictedEdges G column), ∏ a ∈ S, chiPair sgn a (x ∘ e) (y ∘ e)

theorem kernel_of_family (c : Cut) (b : Block c) (column : ℕ)
    (hf : chunksFamily (constants c) b.chunks = nonstars (restrictedEdges (constants c) column))
    {V : Type*} {p : ℕ} [Fact p.Prime] (e : Fin 36 ≃ V) (sgn : Fin 36 → Fin 36 → ℤ) :
    partialKernel (p := p) (constants c) b.chunks e sgn = kernel (constants c) column e sgn := by
  funext x y
  unfold partialKernel kernel
  rw [hf]

def sixPrices (t : Table) (j : Fin 19) : List ℕ :=
  [t j 0 false, t j 0 true, t j 1 false, t j 1 true, t j 2 false, t j 2 true]

theorem polynomial_of_block (c : Cut) (b : Block c) (j : Fin 19) (r : ℝ) :
    partialPolynomial c.graph (ll20Row j).1 r (chunksOutputs (constants c) 0 b.chunks)
      (evenAt c j) (oddAt c j) =
    HistoricalApplied.rowPolynomial c.graph (ll20Row j).1 r (sixPrices b.prices j) := by
  have h := (b.verified 0 (Nat.zero_le _)).prices
  have e (i : Fin 3) : weightSum (chunksOutputs (constants c) 0 b.chunks) (i.val+2) (evenAt c j)
      = b.prices j i false := congrFun (congrFun (congrFun h j) i) false
  have o (i : Fin 3) : weightSum (chunksOutputs (constants c) 0 b.chunks) (i.val+2) (oddAt c j)
      = b.prices j i true := congrFun (congrFun (congrFun h j) i) true
  apply sum_congr rfl
  intro k hk
  rcases (show k = 2 ∨ k = 3 ∨ k = 4 by simpa only [mem_insert, mem_singleton] using hk) with
    rfl | rfl | rfl
  · exact congrArg₂ (fun x y => dyadicPrice 2 x y * completionFactor c.graph (ll20Row j).1 36 2 * r^2) (e 0) (o 0)
  · exact congrArg₂ (fun x y => dyadicPrice 3 x y * completionFactor c.graph (ll20Row j).1 36 3 * r^3) (e 1) (o 1)
  · exact congrArg₂ (fun x y => dyadicPrice 4 x y * completionFactor c.graph (ll20Row j).1 36 4 * r^4) (e 2) (o 2)

theorem mass_le_of_restriction (G : Consts) (column : ℕ) :
    nonstarMass (restrictedEdges G column) ≤ nonstarMass (decT G.ET) := by
  rw [← card_nonstars_eq_mass, ← card_nonstars_eq_mass]
  apply card_le_card
  intro S h
  obtain ⟨hs,hn⟩ := mem_nonstars.mp h
  exact mem_nonstars.mpr ⟨fun a ha => (mem_filter.mp (hs ha)).1, hn⟩

end Sarkozy.HistoricalFull
