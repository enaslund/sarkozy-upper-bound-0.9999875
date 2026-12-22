module

public import Supplement.PhysicalUpperLineDenseHighEmission
public import Supplement.PhysicalUpperLineDenseHighTable

/-! All selected upper primes at least 2^216 satisfy the four signed
corrected-law estimates. The remaining condition only concerns the
indicated smaller primes and the very same chosen physical laws. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.DenseRecords
open Finset Sarkozy.HsumProof Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.Labellings Sarkozy.UpperComparison
open Sarkozy.RecordInduction.UpperRepair Sarkozy.BlockSpecPaper Sarkozy.ComparisonLawPaper
open Sarkozy.CancellationSteps Sarkozy.MainTarget Sarkozy.BlockAnchor Sarkozy.FirstStagePaper
open Sarkozy.F7Repair Sarkozy.BlockAdapter Sarkozy.SpectralC Sarkozy.Recentering Sarkozy.Extraction EmittedTensor Sarkozy.Cuts

variable {w : Target.Weil} {A : LocalInputs}

/-- One of the original signed conditions for one specified physical prime. -/
def SignedChangeAt (D : Corrections w A) (b : UpperPrice.UpperBlock) (s : Bool) (i : {j : PaperJ0 // paperAtomMap (paperBlockOf PaperNumbers.paperCell) j=.inr b.2.val}) : Prop :=
  let φ := representative s
  let n := upperNe w (upperConfig A b)
  let pr := primes b.2.val
  let O := pair φ pr (old pr n) i
  let Q := pair φ pr (primeLaw D b s φ (representative_changed s)) i
  let m := marginal φ pr n i
  ∀ (sk : Bool) (f g : Output (pr i) → ℝ),m.expect f=0 → m.expect g=0 →
    |NormBoundsPaper2.chg1 (Nine.Strict.matrixOf Q) (Nine.Strict.matrixOf O) (1/2)
      (if sk then -(1/2) else 1/2) (if sk then 0 else 1) f g|≤price b s sk*nrm m f*nrm m g

private theorem component_high (b : UpperPrice.UpperBlock) (v : Fin 3) (data : ∀ a, rawEstimates w A b v a)
    (i) (high : 2^216≤primes b.2.val i)
    (matchVariant : HighTable.variant b.1 (DenseMerge.isRL v)=v)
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
  have h := DenseMerge.High.emitted_change v (prime_ge_P3 b i) (blockPrimes_mod_ge _ i).1 (primeWeil w b i)
    (n.one _ _ i) (n.two _ _ i) high (fun a=>data a i) φ changed f g sk
  have c := HighTable.scalar b (DenseMerge.isRL v) sk i
  dsimp only at c
  rw [matchVariant] at c
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right c (nrm_nonneg ..)) (nrm_nonneg ..))

theorem signedChangeAt_high (D : Corrections w A) (b : UpperPrice.UpperBlock) (s : Bool) (i)
    (high : 2^216≤primes b.2.val i) : SignedChangeAt D b s i := by
  intro sk f g _ _
  cases s
  · by_cases early : b.1.val<301
    · have matchVariant : HighTable.variant b.1 (DenseMerge.isRL 1)=1 := by simp only [HighTable.variant,leVariant,show DenseMerge.isRL 1=false by decide,Bool.false_eq_true,ite_false,ite_eq_left early]
      have e : primeLaw D b false (representative false) (representative_changed false)=
          componentPrime (w:=w) (A:=A) b 1 (D.le b) _ _ := ite_eq_left early
      rw [e]
      exact component_high (w:=w) (A:=A) b 1 (D.le b) i high matchVariant _ _ sk f g
    · have matchVariant : HighTable.variant b.1 (DenseMerge.isRL 0)=0 := by simp only [HighTable.variant,leVariant,show DenseMerge.isRL 0=false by decide,Bool.false_eq_true,ite_false,ite_eq_right early]
      have e : primeLaw D b false (representative false) (representative_changed false)=
          componentPrime (w:=w) (A:=A) b 0 (D.le b) _ _ := ite_eq_right early
      rw [e]
      exact component_high (w:=w) (A:=A) b 0 (D.le b) i high matchVariant _ _ sk f g
  · exact component_high (w:=w) (A:=A) b 2 (fun _=>D.el b) i high rfl _ _ sk f g

/-- The four signs and orientations only need to be assumed below 2^216. -/
def LowerCorrectedForms (D : Corrections w A) : Prop :=
  ∀ b s i, primes b.2.val i<2^216 → SignedChangeAt D b s i

theorem lowerCorrectedForms_iff (D : Corrections w A) : LowerCorrectedForms D ↔ CorrectedForms D := by
  constructor
  · intro low b s i
    by_cases h : primes b.2.val i<2^216
    · exact low b s i h
    · exact signedChangeAt_high D b s i (Nat.le_of_not_gt h)
  · intro full b s i _
    exact full b s i

end Sarkozy.RecordInduction.Selected.Repair.DenseRecords
