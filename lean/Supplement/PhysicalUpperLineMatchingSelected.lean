module

public import Supplement.PhysicalUpperLineMatchingLayer
public import Supplement.PhysicalUpperLineShiftSelected

/-! Price the two CL records at every band. Eight LR and RL changed records remain. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair
open Finset Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.BlockSpecPaper Sarkozy.HsumProof
open Sarkozy.UpperComparison Sarkozy.RecordInduction.UpperRepair Sarkozy.Labellings
open Sarkozy.ComparisonLawPaper Sarkozy.CancellationSteps Sarkozy.MainTarget Sarkozy.BlockAnchor Sarkozy.FirstStagePaper

def mergeLineRemaining (t : PType × PType) := lineRemaining t && decide (t≠ConstantLine.state)

theorem merge_line_remaining_count :
    (univ.filter fun j : UpIdx => upperFate j=.changed ∧ mergeLineRemaining j.2.1=true).card=8 := by decide +kernel

private theorem constant_line_prices (k : Fin 310) :
    (changedOf ConstantLine.state).card*ConstantLine.price false ≤ (UpperPrice.stateCap k ConstantLine.state).1 ∧
    (changedOf ConstantLine.state).card*ConstantLine.price true ≤ (UpperPrice.stateCap k ConstantLine.state).2 := by
  revert k; decide +kernel

noncomputable def constantLineUpper (w : Target.Weil) (four : Target.FourCycle) (A : LocalInputs) (b : UpperPrice.UpperBlock)
    (φ : pattern ConstantLine.state) :
    UpperRepair.Layer (primes b.2.val) (upperNe w (upperConfig A b)) (BlockSpecPaper.blockScale b.2.val)
      ConstantLine.state φ (ConstantLine.price false:ℝ) (ConstantLine.price true:ℝ) := by
  let pr := primes b.2.val
  let hn := upperNe w (upperConfig A b)
  let r := BlockSpecPaper.blockScale b.2.val
  have hleast : 2^47≤blockLeast b.2.val := by
    have h := siteStart_le_blockLeast b.2.val
    rw [site b] at h
    exact (le_trans (by decide : 2^47≤P3) (P3_le_bandStart b.1)).trans h
  have hp (i) : 2^47≤pr i := hleast.trans (blockLeast_le _ i)
  have h3 (i) : pr i%4=3 := (blockPrimes_mod_ge b.2.val i).1
  have h4 (i) : Extraction.FourCycleBound (pr i) := DLK.fourCycleBound four (by have := hp i;omega)
  have hpos : 0<(blockLeast b.2.val:ℝ) := by exact_mod_cast (show 0<blockLeast b.2.val by omega)
  have hr (i) : (√(pr i:ℝ))⁻¹≤r := by
    dsimp only [r]
    rw [MainFinal.blockScale_eq_inv_sqrt,one_div]
    exact inv_anti₀ (Real.sqrt_pos.mpr hpos) (Real.sqrt_le_sqrt (by exact_mod_cast blockLeast_le b.2.val i))
  have small : r≤1/1000 := by
    dsimp only [r];rw [MainFinal.blockScale_eq_inv_sqrt,one_div]
    have h : 1000≤√(blockLeast b.2.val:ℝ) := (Real.le_sqrt (by norm_num) hpos.le).mpr
      (by exact_mod_cast (show 1000^2≤blockLeast b.2.val by omega))
    simpa only [one_div] using inv_anti₀ (by norm_num) h
  exact ConstantLine.priced pr hn φ h3 hp w h4 r (blockScale_pos _).le hr small

structure MergeLineRecords (w : Target.Weil) (A : LocalInputs) where
  cs : UpperPrice.UpperBlock → UpIdx → ℝ
  ca : UpperPrice.UpperBlock → UpIdx → ℝ
  cs_nonneg : ∀ b j,mergeLineRemaining j.2.1=true → 0≤cs b j
  ca_nonneg : ∀ b j,mergeLineRemaining j.2.1=true → 0≤ca b j
  layer : ∀ b t,mergeLineRemaining t=true → ∀ φ,upperFate (ordinary t φ)=.changed →
    UpperRepair.Layer (primes b.2.val) (upperNe w (upperConfig A b)) (BlockSpecPaper.blockScale b.2.val)
      t φ (cs b (ordinary t φ)) (ca b (ordinary t φ))
  ledger : ∀ b t,mergeLineRemaining t=true →
    (∑ j ∈ changedOf t,cs b j)≤((UpperPrice.stateCap b.1 t).1:ℝ) ∧
    (∑ j ∈ changedOf t,ca b j)≤((UpperPrice.stateCap b.1 t).2:ℝ)

noncomputable def withCL (skew : Bool) (other : UpIdx → ℝ) (j : UpIdx) : ℝ :=
  if j.2.1=ConstantLine.state then (ConstantLine.price skew:ℝ) else other j

noncomputable def MergeLineRecords.toRemaining {w A} (O : MergeLineRecords w A) (four : Target.FourCycle) :
    RemainingLineRecords w A where
  cs b := withCL false (O.cs b)
  ca b := withCL true (O.ca b)
  cs_nonneg b j h := by
    unfold withCL; split
    · norm_num [ConstantLine.price]
    · exact O.cs_nonneg b j (by simp_all [mergeLineRemaining])
  ca_nonneg b j h := by
    unfold withCL; split
    · norm_num [ConstantLine.price]
    · exact O.ca_nonneg b j (by simp_all [mergeLineRemaining])
  layer b t h φ hc := by
    by_cases e : t=ConstantLine.state
    · subst t; simpa only [withCL,ordinary,ite_true] using constantLineUpper w four A b φ
    · simpa only [withCL,ordinary,e,ite_false] using O.layer b t (by simp [mergeLineRemaining,h,e]) φ hc
  ledger b t h := by
    by_cases e : t=ConstantLine.state
    · subst t
      have eq (skew : Bool) (f : UpIdx → ℝ) :
          (∑ j ∈ changedOf ConstantLine.state,withCL skew f j)=((changedOf ConstantLine.state).card:ℝ)*(ConstantLine.price skew:ℝ) := by
        calc _ = ∑ _ ∈ changedOf ConstantLine.state,(ConstantLine.price skew:ℝ) :=
                    sum_congr rfl fun j hj => by simp only [withCL,(mem_filter.mp hj).2.2,ite_true]
             _ = _ := by simp only [sum_const,nsmul_eq_mul]
      rw [eq,eq]
      exact_mod_cast constant_line_prices b.1
    · have eq (skew : Bool) (f : UpIdx → ℝ) : (∑ j ∈ changedOf t,withCL skew f j)=∑ j ∈ changedOf t,f j := by
        apply sum_congr rfl
        intro j hj;unfold withCL;rw [(mem_filter.mp hj).2.2,ite_eq_right e]
      rw [eq,eq];exact O.ledger b t (by simp [mergeLineRemaining,h,e])

/-- Signed estimates for a fixed law at the original aggregate band caps.
The per-record prices may differ between emission patterns. -/
structure MergeTranslationPrices (w : Target.Weil) (A : LocalInputs) where
  cs : UpperPrice.UpperBlock → UpIdx → ℝ
  ca : UpperPrice.UpperBlock → UpIdx → ℝ
  cs_nonneg : ∀ b j,mergeLineRemaining j.2.1=true → 0≤cs b j
  ca_nonneg : ∀ b j,mergeLineRemaining j.2.1=true → 0≤ca b j
  forms : ∀ b t,mergeLineRemaining t=true → ∀ φ,upperFate (ordinary t φ)=.changed →
    let D := translationLaw w A b φ
    let pr := primes b.2.val
    let hn := upperNe w (upperConfig A b)
    let r := BlockSpecPaper.blockScale b.2.val
    ∀ f g, let B := observedForm pr hn φ D.law
           let n := observedNorm pr hn φ
           |(B f g+B g f)/2| ≤ cs b (ordinary t φ)*r*n f*n g ∧
           |(B f g-B g f)/2| ≤ ca b (ordinary t φ)*r*n f*n g
  ledger : ∀ b t,mergeLineRemaining t=true →
    (∑j∈changedOf t,cs b j)≤((UpperPrice.stateCap b.1 t).1:ℝ) ∧
    (∑j∈changedOf t,ca b j)≤((UpperPrice.stateCap b.1 t).2:ℝ)

noncomputable def MergeTranslationPrices.toRemaining {w A} (P : MergeTranslationPrices w A) : MergeLineRecords w A where
  cs := P.cs
  ca := P.ca
  cs_nonneg := P.cs_nonneg
  ca_nonneg := P.ca_nonneg
  layer b t ht φ hc := { toLayerLaw := translationLaw w A b φ
                         sym := fun f g=>(P.forms b t ht φ hc f g).1
                         skew := fun f g=>(P.forms b t ht φ hc f g).2 }
  ledger := P.ledger

end Sarkozy.RecordInduction.Selected.Repair
