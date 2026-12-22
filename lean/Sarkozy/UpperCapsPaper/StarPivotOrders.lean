module

public import Sarkozy.UpperCapsPaper.StarPivotEnumeration
public import Sarkozy.SecondOrder.DirectStarInputs
public import Sarkozy.SpectralD.RootTables
public import Sarkozy.SpectralD.RootOneFast.LL22

/-! # Physical half-vertex orders and signed coefficients for Certificate 27.9 -/

@[expose] public section

namespace Sarkozy.UpperCapsPaper.StarPivot

open Sarkozy.SpectralD.Root
open scoped BigOperators

/-- Transport comparison by position in a witness permutation to the physical half. -/
abbrev orderOnHalf {U : Type*} (code : U → Nat) (order : List Nat)
    (hinj : Function.Injective code) (hmem : ∀ u, code u ∈ order) : LinearOrder U :=
  LinearOrder.lift' (fun u => order.idxOf (code u)) fun a _ h =>
    hinj ((List.idxOf_inj (hmem a)).mp h)

abbrev LL20_normLinear : LinearOrder LL20.cut.Half := orderOnHalf (fun k => slotCode k.1)
  LL20_normOrder (slotCode_injective.comp Subtype.val_injective) (by decide +kernel)

abbrev LL20_meanLinear : LinearOrder LL20.cut.Half := orderOnHalf (fun k => slotCode k.1)
  (meanOrder LL20_sigTable) (slotCode_injective.comp Subtype.val_injective) (by decide +kernel)

abbrev LL22_normLinear : LinearOrder LL22.cut.Half := orderOnHalf (fun k => slotCode k.1 / 2)
  LL22_normOrder LL22_code_injective (by decide +kernel)

abbrev LL22_meanLinear : LinearOrder LL22.cut.Half := orderOnHalf (fun k => slotCode k.1 / 2)
  (meanOrder LL22_sigTable) LL22_code_injective (by decide +kernel)

private theorem rowSign_eq (row : List Int) (j : Nat) (s : Int) (hs : row.getD j 0 = s)
    (h : s = 1 ∨ s = -1 ∨ s = 0) : columnSign (rowSigns row) j = s := by
  simp only [columnSign, (rowSigns_bits row j).1, (rowSigns_bits row j).2, hs]
  rcases h with rfl | rfl | rfl <;> decide

theorem LL20_columnSign (j k : LL20.cut.Half) :
    columnSign (rowSigns (LL20_sigTable.getD (slotCode j.1) [])) (slotCode k.1) = LL20.sgn j k :=
  rowSign_eq _ _ _ (LL20_sgn_table j k).symm (sgn_cases LL20 j k)

theorem LL22_columnSign (j k : LL22.cut.Half) :
    columnSign (rowSigns (LL22_sigTable.getD (slotCode j.1 / 2) [])) (slotCode k.1 / 2) =
    LL22.sgn j k := rowSign_eq _ _ _ (LL22_sgn_table j k).symm (sgn_cases LL22 j k)

/-- The witness degree is the count actually used by the pinned graph law. -/
theorem LL20_degree (j : LL20.cut.Half) :
    (SecondOrder.graphNbrs LL20.halfGraph j).card = degree LL20_sigTable (slotCode j.1) := by
  rw [← SecondOrder.nbrCount_erase_self, nbrCount_eq LL20 LL20_G]
  revert j
  decide +kernel

theorem LL22_degree (j : LL22.cut.Half) :
    (SecondOrder.graphNbrs LL22.halfGraph j).card = degree LL22_sigTable (slotCode j.1 / 2) := by
  rw [← SecondOrder.nbrCount_erase_self, nbrCount_eq LL22 LL22_G]
  revert j
  decide +kernel

variable {p : ℕ} [Fact p.Prime]

/-- At class three, every star polynomial coefficient of the true cut is the signed product. -/
theorem starCoef_three (D : Cuts.SpecData Slot) (hp : p % 4 = 3) (k : D.cut.Half)
    (T : Finset D.cut.Half) : Spectral.starCoef (p := p) D k T = ∏ j ∈ T, (D.sgn j k : ℝ) :=
  Finset.prod_congr rfl fun j _ => chi_int hp _ (sgn_cases D j k)

/-- The sign is zero outside the cross neighbourhood, so the coefficient equals the sum of
the column products over all columns as in the mask computation. -/
theorem starCoeff_three (D : Cuts.SpecData Slot) (hp : p % 4 = 3) (T : Finset D.cut.Half) :
    SecondOrder.starCoeff D.Nset (Spectral.starCoef (p := p) D) T =
      ∑ k, ∏ j ∈ T, (D.sgn j k : ℝ) := by
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : T ⊆ D.Nset k
  · simp [h, starCoef_three D hp]
  · obtain ⟨i, hi, hn⟩ := Finset.not_subset.mp h
    have hz : D.sgn i k = 0 := by simpa [Cuts.SpecData.Nset] using hn
    simp only [h, ite_false]
    exact (Finset.prod_eq_zero hi (by simp [hz])).symm

private theorem even_of_mixed (D : Cuts.SpecData Slot) (hp : p % 4 = 3)
    (hs : ∀ k : D.cut.Half, (∃ j, D.sgn j k = -1) ∧ (∃ j, D.sgn j k = 1))
    (hn : Fintype.card D.cut.Half = 36) :
    SecondOrder.starBEven D.Nset (Spectral.starCoef (p := p) D) = -36 := by
  have hcoef : Spectral.starCoef (p := p) D = fun k T => ∏ j ∈ T, (D.sgn j k : ℝ) :=
    funext fun k => funext fun T => starCoef_three D hp k T
  rw [hcoef, SecondOrder.starBEven_eq_prod]
  have hcol (k : D.cut.Half) : (∏ j ∈ D.Nset k, (1 + (D.sgn j k : ℝ))) = 0 ∧
      (∏ j ∈ D.Nset k, (1 - (D.sgn j k : ℝ))) = 0 := by
    obtain ⟨⟨j,hj⟩,⟨l,hl⟩⟩ := hs k
    have hj' : j ∈ D.Nset k := by simp [Cuts.SpecData.Nset, hj]
    have hl' : l ∈ D.Nset k := by simp [Cuts.SpecData.Nset, hl]
    exact ⟨Finset.prod_eq_zero hj' (by simp [hj]), Finset.prod_eq_zero hl' (by simp [hl])⟩
  simp [fun k => (hcol k).1, fun k => (hcol k).2]
  exact_mod_cast (by simpa using hn : D.cut.half.card = 36)

theorem LL20_starBEven (hp : p % 4 = 3) :
    SecondOrder.starBEven LL20.Nset (Spectral.starCoef (p := p) LL20) = -36 := by
  apply even_of_mixed LL20 hp _ (by decide +kernel)
  simp only [LL20_sgn_table]
  decide +kernel

theorem LL22_starBEven (hp : p % 4 = 3) :
    SecondOrder.starBEven LL22.Nset (Spectral.starCoef (p := p) LL22) = -36 := by
  apply even_of_mixed LL22 hp _ (by decide +kernel)
  simp only [LL22_sgn_table]
  decide +kernel

end Sarkozy.UpperCapsPaper.StarPivot
