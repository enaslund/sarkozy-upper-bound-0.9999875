module

public import Supplement.PhysicalUpperStrictField
public import Supplement.PhysicalUpperNine

/-! Insert the four proved SS records into every upper block of the published
partition. Only the other states need supplied laws or a state ledger. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair
open Finset Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.BlockSpecPaper Sarkozy.HsumProof
open Sarkozy.UpperComparison Sarkozy.RecordInduction.UpperRepair Sarkozy.Labellings
open Sarkozy.RecordInduction.UpperRepair.Nine.Strict
open Sarkozy.ComparisonLawPaper Sarkozy.CancellationSteps Sarkozy.MainTarget Sarkozy.BlockAnchor Sarkozy.FirstStagePaper

noncomputable def strictUpperLayer (w : Target.Weil) (A : LocalInputs) (b : UpperPrice.UpperBlock)
    (φ : Pattern) : UpperRepair.Layer (primes b.2.val) (upperNe w (upperConfig A b)) (BlockSpecPaper.blockScale b.2.val)
      (.S,.S) φ 1.208 1.208 := by
  let hn := upperNe w (upperConfig A b)
  letI full (i) : Nonempty (Full (ZMod (primes b.2.val i))) := by
    obtain ⟨x,hx⟩ := hn.two .E .E i
    exact ⟨fullEquiv.symm ⟨x,hx⟩⟩
  letI halves (i) : Nonempty (Half (ZMod (primes b.2.val i))) := ⟨readFull 0 (Classical.choice (full i))⟩
  have hleast : 2^47 ≤ blockLeast b.2.val := by
    have h := siteStart_le_blockLeast b.2.val
    rw [site b] at h
    exact (le_trans (by decide : 2^47≤P3) (P3_le_bandStart b.1)).trans h
  have hpos : 0 < (blockLeast b.2.val:ℝ) := by exact_mod_cast (show 0 < blockLeast b.2.val by omega)
  have rootpos := Real.sqrt_pos.mpr hpos
  apply fieldLayer (primes b.2.val) hn φ (fun i => hleast.trans (blockLeast_le _ i))
    (fun i => (blockPrimes_mod_ge b.2.val i).1) _ _ (blockScale_pos _).le
  · rw [MainFinal.blockScale_eq_inv_sqrt,one_div]
    have h100 : 100 ≤ √(blockLeast b.2.val:ℝ) := by
      rw [Real.le_sqrt (by norm_num) hpos.le]
      exact_mod_cast (show 100^2 ≤ blockLeast b.2.val by omega)
    simpa only [one_div] using inv_anti₀ (by norm_num : (0:ℝ)<100) h100
  · intro i
    rw [MainFinal.blockScale_eq_inv_sqrt,one_div]
    exact inv_anti₀ rootpos (Real.sqrt_le_sqrt (by exact_mod_cast blockLeast_le b.2.val i))

/-- Input for upper records in states other than SS. Coefficients at SS are
overwritten before constructing the record family. -/
structure OtherUpperRecords (w : Target.Weil) (A : LocalInputs) where
  cs : UpperPrice.UpperBlock → UpIdx → ℝ
  ca : UpperPrice.UpperBlock → UpIdx → ℝ
  cs_nonneg : ∀ b j, j.2.1 ≠ (.S,.S) → 0 ≤ cs b j
  ca_nonneg : ∀ b j, j.2.1 ≠ (.S,.S) → 0 ≤ ca b j
  layer : ∀ b t, t ≠ (.S,.S) → ∀ φ, upperFate (ordinary t φ) = .changed →
    UpperRepair.Layer (primes b.2.val) (upperNe w (upperConfig A b)) (BlockSpecPaper.blockScale b.2.val)
      t φ (cs b (ordinary t φ)) (ca b (ordinary t φ))
  ledger : ∀ b t, t ≠ (.S,.S) →
    (∑ j ∈ changedOf t,cs b j) ≤ ((UpperPrice.stateCap b.1 t).1 : ℝ) ∧
    (∑ j ∈ changedOf t,ca b j) ≤ ((UpperPrice.stateCap b.1 t).2 : ℝ)

def strictPrice (c : UpIdx → ℝ) (j : UpIdx) : ℝ := if j.2.1=(.S,.S) then 1.208 else c j

variable {w : Target.Weil} {A : LocalInputs} (O : OtherUpperRecords w A)

noncomputable def OtherUpperRecords.records (b : UpperPrice.UpperBlock) : UpperLayer w A b where
  cs := strictPrice (O.cs b)
  ca := strictPrice (O.ca b)
  cs_nonneg j := by
    by_cases h : j.2.1=(.S,.S)
    · norm_num [strictPrice,h]
    · simpa only [strictPrice,h,ite_false] using O.cs_nonneg b j h
  ca_nonneg j := by
    by_cases h : j.2.1=(.S,.S)
    · norm_num [strictPrice,h]
    · simpa only [strictPrice,h,ite_false] using O.ca_nonneg b j h
  layer t φ h := by
    by_cases ht : t=(.S,.S)
    · subst t
      exact strictUpperLayer w A b φ
    · simpa only [strictPrice,ordinary,ht,ite_false] using O.layer b t ht φ h

noncomputable def OtherUpperRecords.toUpperRecordInputs : UpperRecordInputs w A where
  upper := O.records
  ledger b t := by
    change (∑ j ∈ changedOf t,strictPrice (O.cs b) j) ≤ _ ∧ (∑ j ∈ changedOf t,strictPrice (O.ca b) j) ≤ _
    by_cases ht : t=(.S,.S)
    · subst t
      apply Nine.state_prices b.1 (3:Fin 4)
      all_goals
        intro j hj
        have hj' : j.2.1=(.S,.S) := (mem_filter.mp hj).2.2
        norm_num [strictPrice,hj',Nine.perSym,Nine.perSkew]
    · have same (c : UpIdx → ℝ) : (∑ j ∈ changedOf t,strictPrice c j)=∑ j ∈ changedOf t,c j := by
        apply sum_congr rfl
        intro j hj
        simp [strictPrice,(mem_filter.mp hj).2.2,ht]
      rw [same,same]
      exact O.ledger b t ht

end Sarkozy.RecordInduction.Selected.Repair
