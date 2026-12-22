module
public import Supplement.PhysicalUpperLineDenseLowRLPrices
public import Supplement.PhysicalUpperLineDenseLREmission

/-! Selected physical LR corrected-law prices for every eligible prime.
The established RL result covers the entire prime range. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.DenseRecords
open Finset Sarkozy.HsumProof Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.Labellings Sarkozy.UpperComparison
open Sarkozy.RecordInduction.UpperRepair Sarkozy.BlockSpecPaper Sarkozy.ComparisonLawPaper
open Sarkozy.CancellationSteps Sarkozy.MainTarget Sarkozy.BlockAnchor Sarkozy.FirstStagePaper
open Sarkozy.F7Repair Sarkozy.BlockAdapter Sarkozy.SpectralC Sarkozy.Recentering Sarkozy.Extraction EmittedTensor Sarkozy.Cuts

variable {w : Target.Weil} {A : LocalInputs}

private theorem component_lr (b : UpperPrice.UpperBlock) (v : Fin 3) (sv : DenseMerge.isRL v=false) (data : ∀ a, rawEstimates w A b v a)
    (i)
    (matchVariant : HighTable.variant b.1 false=v)
    (φ : pattern (LineSwap.state (DenseMerge.isRL v))) (changed : upperFate (ordinary _ φ)=.changed)
    (sk : Bool) (f g : Output (primes b.2.val i) → ℝ) :
    let pr := primes b.2.val
    let n := upperNe w (upperConfig A b)
    let O := pair φ pr (old pr n) i
    let Q := pair φ pr (componentPrime (w:=w) (A:=A) b v data φ changed) i
    let m := marginal φ pr n i
    |NormBoundsPaper2.chg1 (Nine.Strict.matrixOf Q) (Nine.Strict.matrixOf O) (1/2)
      (if sk then -(1/2) else 1/2) (if sk then 0 else 1) f g|≤price b (DenseMerge.isRL v) sk*nrm m f*nrm m g := by
  let n := upperNe w (upperConfig A b)
  have h := DenseMerge.Low.LR.emitted_change v sv (prime_ge_P3 b i) (blockPrimes_mod_ge _ i).1 (primeWeil w b i)
    (n.one _ _ i) (n.two _ _ i) (LRTier.tier b.1) (LRTier.eligible b i) (fun a=>data a i) φ changed f g sk
  have c := LRTier.scalar b sk i
  dsimp only at c
  rw [matchVariant] at c
  have eqPrice : price b false sk=price b (DenseMerge.isRL v) sk := by rw [sv]
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (c.trans_eq eqPrice) (nrm_nonneg ..)) (nrm_nonneg ..))

theorem signedChangeAt_lr (D : Corrections w A) (b : UpperPrice.UpperBlock) (i) : SignedChangeAt D b false i := by
  intro sk f g _ _
  by_cases early : b.1.val<301
  · have matchVariant : HighTable.variant b.1 false=1 := by simp only [HighTable.variant,leVariant,Bool.false_eq_true,ite_false,ite_eq_left early]
    have e : primeLaw D b false (representative false) (representative_changed false)=
        componentPrime (w:=w) (A:=A) b 1 (D.le b) _ _ := ite_eq_left early
    rw [e]
    exact component_lr (w:=w) (A:=A) b 1 (by decide) (D.le b) i matchVariant _ _ sk f g
  · have matchVariant : HighTable.variant b.1 false=0 := by simp only [HighTable.variant,leVariant,Bool.false_eq_true,ite_false,ite_eq_right early]
    have e : primeLaw D b false (representative false) (representative_changed false)=
        componentPrime (w:=w) (A:=A) b 0 (D.le b) _ _ := ite_eq_right early
    rw [e]
    exact component_lr (w:=w) (A:=A) b 0 (by decide) (D.le b) i matchVariant _ _ sk f g
/-- All four corrected-law signed singleton comparisons on every eligible selected prime. -/
theorem correctedForms_proved (D : Corrections w A) : CorrectedForms D := by
  intro b s i
  cases s
  · exact signedChangeAt_lr D b i
  · exact signedChangeAt_rl D b i
end Sarkozy.RecordInduction.Selected.Repair.DenseRecords
