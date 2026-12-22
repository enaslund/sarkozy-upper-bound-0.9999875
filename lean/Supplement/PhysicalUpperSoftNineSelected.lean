module

public import Supplement.PhysicalUpperSoftNineField
public import Supplement.PhysicalUpperStrictSelected

/-! The sixteen softened records and four strict SS records, including
their state-ledger sums, on every upper block of the selected partition. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair
open Finset Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.BlockSpecPaper Sarkozy.HsumProof
open Sarkozy.UpperComparison Sarkozy.RecordInduction.UpperRepair Sarkozy.Labellings
open Sarkozy.ComparisonLawPaper Sarkozy.CancellationSteps Sarkozy.MainTarget Sarkozy.BlockAnchor Sarkozy.FirstStagePaper

noncomputable def softUpperLayer (w : Target.Weil) (four : Target.FourCycle) (A : LocalInputs) (b : UpperPrice.UpperBlock)
    (k : Fin 3) (φ : Nine.Pat (Nine.Soft.st k)) (hc : upperFate (ordinary (Nine.Soft.st k) φ)=.changed) :
    UpperRepair.Layer (primes b.2.val) (upperNe w (upperConfig A b)) (BlockSpecPaper.blockScale b.2.val)
      (Nine.Soft.st k) φ (Nine.perSym k.castSucc:ℝ) (Nine.perSkew k.castSucc:ℝ) := by
  let hn := upperNe w (upperConfig A b)
  have hleast : 2^47 ≤ blockLeast b.2.val := by
    have h := siteStart_le_blockLeast b.2.val
    rw [site b] at h
    exact (le_trans (by decide : 2^47 ≤ P3) (P3_le_bandStart b.1)).trans h
  have hp' (i) : 2^47 ≤ primes b.2.val i := hleast.trans (blockLeast_le _ i)
  have hpos : 0<(blockLeast b.2.val:ℝ) := by exact_mod_cast (show 0<blockLeast b.2.val by omega)
  apply Nine.Soft.Stars.Insertion.pricedFieldLayer (primes b.2.val) hn φ hc hp' (fun i => (blockPrimes_mod_ge b.2.val i).1)
    w (fun i => DLK.fourCycleBound four (by have := hp' i;omega)) _ (blockScale_pos _).le
  · intro i
    rw [MainFinal.blockScale_eq_inv_sqrt,one_div]
    exact inv_anti₀ (Real.sqrt_pos.mpr hpos) (Real.sqrt_le_sqrt (by exact_mod_cast blockLeast_le b.2.val i))
  · rw [MainFinal.blockScale_eq_inv_sqrt,one_div]
    have h : 1000 ≤ √(blockLeast b.2.val:ℝ) := (Real.le_sqrt (by norm_num) hpos.le).mpr
      (by exact_mod_cast (show 1000^2 ≤ blockLeast b.2.val by omega))
    simpa only [one_div] using inv_anti₀ (by norm_num : 0<(1000:ℝ)) h

def softIndex : PType × PType → Option (Fin 3)
  | (.D,.D) => some 0
  | (.D,.S) => some 1
  | (.S,.D) => some 2
  | _ => none

theorem softIndex_state : ∀ k : Fin 3,softIndex (Nine.Soft.st k)=some k := by decide +kernel
theorem state_of_softIndex : ∀ t : PType × PType,∀ k : Fin 3,softIndex t=some k → Nine.Soft.st k=t := by decide +kernel

def OutsideNine (t : PType × PType) : Prop := softIndex t=none ∧ t≠(.S,.S)

/-- Records and state ledgers on the remaining states only. -/
structure OutsideNineRecords (w : Target.Weil) (A : LocalInputs) where
  cs : UpperPrice.UpperBlock → UpIdx → ℝ
  ca : UpperPrice.UpperBlock → UpIdx → ℝ
  cs_nonneg : ∀ b j,OutsideNine j.2.1 → 0 ≤ cs b j
  ca_nonneg : ∀ b j,OutsideNine j.2.1 → 0 ≤ ca b j
  layer : ∀ b t,OutsideNine t → ∀ φ,upperFate (ordinary t φ)=.changed →
    UpperRepair.Layer (primes b.2.val) (upperNe w (upperConfig A b)) (BlockSpecPaper.blockScale b.2.val)
      t φ (cs b (ordinary t φ)) (ca b (ordinary t φ))
  ledger : ∀ b t,OutsideNine t →
    (∑ j ∈ changedOf t,cs b j) ≤ ((UpperPrice.stateCap b.1 t).1:ℝ) ∧
    (∑ j ∈ changedOf t,ca b j) ≤ ((UpperPrice.stateCap b.1 t).2:ℝ)

noncomputable def selectSoftPrice (price : Fin 4 → ℚ) (other : UpIdx → ℝ) (j : UpIdx) :=
  match softIndex j.2.1 with
  | some k => (price k.castSucc:ℝ)
  | none => other j

variable {w : Target.Weil} {A : LocalInputs} (O : OutsideNineRecords w A)

noncomputable def OutsideNineRecords.toOther (four : Target.FourCycle) : OtherUpperRecords w A where
  cs b := selectSoftPrice Nine.perSym (O.cs b)
  ca b := selectSoftPrice Nine.perSkew (O.ca b)
  cs_nonneg b j h := by
    cases hs : softIndex j.2.1 with
    | none => simpa only [selectSoftPrice,hs] using O.cs_nonneg b j ⟨hs,h⟩
    | some k => simp only [selectSoftPrice,hs];exact_mod_cast (show 0 ≤ Nine.perSym k.castSucc by fin_cases k <;> decide +kernel)
  ca_nonneg b j h := by
    cases hs : softIndex j.2.1 with
    | none => simpa only [selectSoftPrice,hs] using O.ca_nonneg b j ⟨hs,h⟩
    | some k => simp only [selectSoftPrice,hs];exact_mod_cast (show 0 ≤ Nine.perSkew k.castSucc by fin_cases k <;> decide +kernel)
  layer b t ht φ hc := by
    cases hs : softIndex t with
    | none => simpa only [selectSoftPrice,ordinary,hs] using O.layer b t ⟨hs,ht⟩ φ hc
    | some k =>
      obtain rfl := state_of_softIndex t k hs
      simpa only [selectSoftPrice,ordinary,softIndex_state] using softUpperLayer w four A b k φ hc
  ledger b t ht := by
    cases hs : softIndex t with
    | some k =>
      obtain rfl := state_of_softIndex t k hs
      apply Nine.state_prices b.1 k.castSucc
      all_goals
        intro j hj
        have hj' : j.2.1=Nine.Soft.st k := (mem_filter.mp hj).2.2
        simp only [selectSoftPrice,hj',softIndex_state,le_refl]
    | none =>
      have same (price : Fin 4 → ℚ) (c : UpIdx → ℝ) :
          (∑ j ∈ changedOf t,selectSoftPrice price c j)=∑ j ∈ changedOf t,c j := by
        apply sum_congr rfl
        intro j hj
        simp only [selectSoftPrice,(mem_filter.mp hj).2.2,hs]
      rw [same,same]
      exact O.ledger b t ⟨hs,ht⟩

end Sarkozy.RecordInduction.Selected.Repair
