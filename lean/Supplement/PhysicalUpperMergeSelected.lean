module

public import Supplement.PhysicalUpperMergeShifted
public import Supplement.PhysicalUpperMergeLedger

/-! The final six-query comparison uses constructed records on eight states.
The four states involving a line and a merge or a constant contain the
twelve remaining changed records. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair
open Finset Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.BlockSpecPaper Sarkozy.HsumProof
open Sarkozy.UpperComparison Sarkozy.RecordInduction.UpperRepair Sarkozy.Labellings
open Sarkozy.ComparisonLawPaper Sarkozy.CancellationSteps Sarkozy.MainTarget Sarkozy.BlockAnchor Sarkozy.FirstStagePaper

noncomputable def raisePrice {ι : Type} [Fintype ι] [DecidableEq ι] {pr : ι → ℕ} [∀ i,Fact (pr i).Prime]
    {hn : UpperNonempty pr} {r c d : ℝ} {t φ} (L : UpperRepair.Layer pr hn r t φ c c) (hr : 0≤r) (h : c≤d) : UpperRepair.Layer pr hn r t φ d d where
  toLayerLaw := L.toLayerLaw
  sym f g := (L.sym f g).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h hr) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  skew f g := (L.skew f g).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h hr) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))

noncomputable def mergeUpperLayer (w : Target.Weil) (four : Target.FourCycle) (A : LocalInputs) (b : UpperPrice.UpperBlock)
    (t : PType × PType) (ht : mergeState t=true) (φ : pattern t) :
    UpperRepair.Layer (primes b.2.val) (upperNe w (upperConfig A b)) (BlockSpecPaper.blockScale b.2.val)
      t φ (mergeCharge t φ:ℝ) (mergeCharge t φ:ℝ) := by
  let pr := primes b.2.val
  let hn := upperNe w (upperConfig A b)
  let r := BlockSpecPaper.blockScale b.2.val
  have hleast : 2^47≤blockLeast b.2.val := by
    have h := siteStart_le_blockLeast b.2.val
    rw [site b] at h
    exact (le_trans (by decide : 2^47 ≤ P3) (P3_le_bandStart b.1)).trans h
  have hp (i) : 2^47≤pr i := hleast.trans (blockLeast_le _ i)
  have h3 (i) : pr i%4=3 := (blockPrimes_mod_ge b.2.val i).1
  have h4 (i) : Extraction.FourCycleBound (pr i) := DLK.fourCycleBound four (by have := hp i;omega)
  have hpos : 0<(blockLeast b.2.val:ℝ) := by exact_mod_cast (show 0<blockLeast b.2.val by omega)
  have hr (i) : (√(pr i:ℝ))⁻¹≤r := by
    dsimp only [r]
    rw [MainFinal.blockScale_eq_inv_sqrt,one_div]
    exact inv_anti₀ (Real.sqrt_pos.mpr hpos) (Real.sqrt_le_sqrt (by exact_mod_cast blockLeast_le b.2.val i))
  have r0 : 0≤r := (blockScale_pos _).le
  have small : r≤1/1000 := by
    dsimp only [r]
    rw [MainFinal.blockScale_eq_inv_sqrt,one_div]
    have h : 1000≤√(blockLeast b.2.val:ℝ) := (Real.le_sqrt (by norm_num) hpos.le).mpr
      (by exact_mod_cast (show 1000^2 ≤ blockLeast b.2.val by omega))
    simpa only [one_div] using inv_anti₀ (by norm_num : 0<(1000:ℝ)) h
  letI full (i) : Nonempty (Nine.Strict.Full (ZMod (pr i))) := by
    obtain ⟨x,hx⟩ := hn.two .E .E i
    exact ⟨Nine.Strict.fullEquiv.symm ⟨x,hx⟩⟩
  letI halves (i) : Nonempty (Nine.Strict.Half (ZMod (pr i))) := ⟨Nine.Strict.readFull 0 (Classical.choice (full i))⟩
  obtain ⟨x,y⟩ := t
  cases x <;> cases y <;> try (exact False.elim (Bool.noConfusion ht))
  case D.R =>
    by_cases h : φ.1=0
    · simpa only [mergeCharge,h,ite_true,Rat.cast_ofNat] using Rename.drShifted pr hn hp h3 w h4 r r0 hr small φ h
    · simp only [mergeCharge,h,ite_false,Rat.cast_ofNat]
      apply raisePrice (Rename.drDirect pr hn hp h3 r hr r0 small w h4 φ h) r0
      exact_mod_cast (show Nine.perSym 1+Nine.perSkew 1≤4 by decide +kernel)
  case R.D =>
    by_cases h : φ.1.2=2
    · simp only [mergeCharge,h,ite_true,Rat.cast_ofNat]
      apply raisePrice (Rename.rdShifted pr hn hp h3 w h4 r r0 hr small φ h) r0
      exact_mod_cast (show Nine.perSym 2+Nine.perSkew 2+10≤12 by decide +kernel)
    · simp only [mergeCharge,h,ite_false,Rat.cast_ofNat]
      apply raisePrice (Rename.rdDirect pr hn hp h3 r hr r0 small w h4 φ h) r0
      exact_mod_cast (show Nine.perSym 2+Nine.perSkew 2≤2 by decide +kernel)
  case S.R =>
    exact raisePrice (Rename.srLayer pr hn hp h3 r hr r0 small φ) r0 (by norm_num [mergeCharge])
  case R.S =>
    exact raisePrice (Rename.rsLayer pr hn hp h3 r hr r0 small φ) r0 (by norm_num [mergeCharge])

structure LineRecords (w : Target.Weil) (A : LocalInputs) where
  cs : UpperPrice.UpperBlock → UpIdx → ℝ
  ca : UpperPrice.UpperBlock → UpIdx → ℝ
  cs_nonneg : ∀ b j,lineState j.2.1=true → 0 ≤ cs b j
  ca_nonneg : ∀ b j,lineState j.2.1=true → 0 ≤ ca b j
  layer : ∀ b t,lineState t=true → ∀ φ,upperFate (ordinary t φ)=.changed →
    UpperRepair.Layer (primes b.2.val) (upperNe w (upperConfig A b)) (BlockSpecPaper.blockScale b.2.val)
      t φ (cs b (ordinary t φ)) (ca b (ordinary t φ))
  ledger : ∀ b t,lineState t=true →
    (∑ j ∈ changedOf t,cs b j) ≤ ((UpperPrice.stateCap b.1 t).1:ℝ) ∧
    (∑ j ∈ changedOf t,ca b j) ≤ ((UpperPrice.stateCap b.1 t).2:ℝ)

noncomputable def useLine (other : UpIdx → ℝ) (j : UpIdx) : ℝ :=
  if lineState j.2.1=true then other j else (changedCharge j:ℝ)

theorem disjoint_states : ∀ t,mergeState t=true → lineState t=false := by decide +kernel

noncomputable def LineRecords.toOutside {w A} (O : LineRecords w A) (four : Target.FourCycle) : OutsideNineRecords w A where
  cs b := useLine (O.cs b)
  ca b := useLine (O.ca b)
  cs_nonneg b j _ := by unfold useLine;split <;> first | exact O.cs_nonneg b j (by assumption) | exact_mod_cast charge_nonneg j
  ca_nonneg b j _ := by unfold useLine;split <;> first | exact O.ca_nonneg b j (by assumption) | exact_mod_cast charge_nonneg j
  layer b t ht φ hc := by
    cases hl : lineState t with
    | true => simpa only [useLine,ordinary,hl,ite_true] using O.layer b t hl φ hc
    | false =>
      have hm : mergeState t=true := by
        cases h : mergeState t with
        | true => rfl
        | false =>
          have mem : ordinary t φ ∈ changedOf t := mem_filter.mpr ⟨mem_univ _,hc,rfl⟩
          rw [(other_states t ht h hl).1] at mem
          exact False.elim (notMem_empty _ mem)
      simpa only [useLine,ordinary,changedCharge,hl,Bool.false_eq_true,ite_false] using mergeUpperLayer w four A b t hm φ
  ledger b t ht := by
    cases hl : lineState t with
    | true =>
      have same (c : UpIdx → ℝ) : (∑ j ∈ changedOf t,useLine c j)=∑ j ∈ changedOf t,c j := by
        apply sum_congr rfl;intro j hj
        simp only [useLine,(mem_filter.mp hj).2.2,hl,ite_true]
      simp only [same];exact O.ledger b t hl
    | false =>
      have same (c : UpIdx → ℝ) : (∑ j ∈ changedOf t,useLine c j)=(mergeSum t:ℝ) := by
        rw [←merge_sums,Rat.cast_sum]
        apply sum_congr rfl;intro j hj
        simp only [useLine,(mem_filter.mp hj).2.2,hl,Bool.false_eq_true,ite_false]
      simp only [same]
      cases hm : mergeState t with
      | true => exact_mod_cast published_merge_prices b.1 t hm
      | false =>
        have h := other_states t ht hm hl
        have z : mergeSum t=0 := by rw [←merge_sums,h.1,sum_empty]
        rw [z,Rat.cast_zero];exact_mod_cast empty_caps h.2 b.1

end Sarkozy.RecordInduction.Selected.Repair
