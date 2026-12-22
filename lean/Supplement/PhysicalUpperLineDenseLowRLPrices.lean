module
public import Supplement.PhysicalUpperLineDenseLowTable
public import Supplement.PhysicalUpperLineDenseLowEmission
public import Supplement.PhysicalUpperLineDenseLowRLNonstar
public import Supplement.PhysicalUpperLineDenseHighPrices

/-! Both signs of the RL emission are proved for every selected upper prime
on the very same corrected law. Only sub-2^216 LR prices remain. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.DenseRecords
open Finset Sarkozy.HsumProof Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.Labellings Sarkozy.UpperComparison
open Sarkozy.RecordInduction.UpperRepair Sarkozy.BlockSpecPaper Sarkozy.ComparisonLawPaper
open Sarkozy.CancellationSteps Sarkozy.MainTarget Sarkozy.BlockAnchor Sarkozy.FirstStagePaper
open Sarkozy.F7Repair Sarkozy.BlockAdapter Sarkozy.SpectralC Sarkozy.Recentering Sarkozy.Extraction EmittedTensor Sarkozy.Cuts

variable {w : Target.Weil} {A : LocalInputs}

theorem signedChangeAt_rl (D : Corrections w A) (b : UpperPrice.UpperBlock) (i) : SignedChangeAt D b true i := by
  intro sk f g _ _
  let n:=upperNe w (upperConfig A b)
  have h:=DenseMerge.Low.emitted_change (prime_ge_P3 b i) (blockPrimes_mod_ge _ i).1 (primeWeil w b i)
    (n.one _ _ i) (n.two _ _ i) (fun _=>D.el b i)
    (fun a=>DenseMerge.Low.softened_RL a ((by decide : 2^47≤P3).trans (prime_ge_P3 b i)) (primeWeil w b i) (n.one _ _ i))
    (representative true) (representative_changed true) f g sk
  have c:=LowTable.scalar b sk i
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right c (nrm_nonneg ..)) (nrm_nonneg ..))

/-- The only remaining singleton estimates concern LR on selected primes below
2^216. Both symmetric and skew RL prices are proved on the full range. -/
def RemainingLRForms (D : Corrections w A) : Prop :=
  ∀ b i, primes b.2.val i<2^216 → SignedChangeAt D b false i

theorem remainingLRForms_iff (D : Corrections w A) : RemainingLRForms D ↔ CorrectedForms D := by
  constructor
  · intro low b s i
    cases s
    · by_cases hp : primes b.2.val i<2^216
      · exact low b i hp
      · exact signedChangeAt_high D b false i (Nat.le_of_not_gt hp)
    · exact signedChangeAt_rl D b i
  · intro full b i _
    exact full b false i
end Sarkozy.RecordInduction.Selected.Repair.DenseRecords
