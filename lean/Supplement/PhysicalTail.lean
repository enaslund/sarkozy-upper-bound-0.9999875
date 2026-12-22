module

public import Supplement.RecordInduction
public import Sarkozy.BlockSpecPaper.Spec
public import Sarkozy.TailCorrCore.ProvedTail
public import Sarkozy.TailUnit.Main

/-!
# The sharp conditional induction for the construction's tail law

The tail coordinates are the actual primes between the construction's cutoff
and the lift cutoff. The component laws are the finite-field tail mixture at
these primes. Below the tail cutoff the total family is extended by uniform
laws. The moment and marginal results and the eleven graph-cut and ten row
estimates of the tail are applied to exactly this family.

The prefix combines the prescribed clique laws with supplied block atoms.
The last theorem specializes those atoms to the ALLp construction when its
analytic inputs are available. The closing estimates and primitive ledger bounds
still concern the resulting single product law at the upgraded density exponent.
-/

@[expose] public section

namespace Sarkozy.RecordInduction

open Sarkozy.CancellationSteps Sarkozy.Functional Sarkozy.PartV Sarkozy.PartVLaws
open Sarkozy.Comparison (PrimitiveLedger paperLaw)

/-- The physical tail law has unit mixed moment above a prime threshold. -/
theorem physicalTail_unit (hW : Target.Weil) :
    ∃ p₀ : ℕ, ∀ (q : ℕ) [NeZero q], q.Prime → p₀ ≤ q →
      MixedLpBound (tailFamilyFrom P4 q) 36 1 := by
  obtain ⟨p₀, hp₀⟩ := TailUnit.tailLawFamily_unit hW
  refine ⟨max p₀ P4, fun q _ hq hle => ?_⟩
  rw [tailFamilyFrom_eq P4 q hq (le_of_max_le_right hle)]
  exact hp₀ q hq (le_of_max_le_left hle)

/-- For the physical prime sets and tail laws, the three named analytic inputs
give all required tail structural properties. The prefix law is assembled from
the clique laws and block atoms. -/
theorem physicalTail_powerSavingBound {B : Type} [Fintype B] [DecidableEq B]
    {blockOf : PaperJ0 → B} (Bk : PaperBlockAtoms blockOf)
    (hW : Target.Weil) (hMR : Target.MovingRoot) (hFour : Target.FourCycle)
    {l : PrimitiveLedger} (hl : l.Bounds)
    (e : Param.ClosingEstimates params (prefixedFunctional paperM0 paperTail
      (paperLaw paperM0 paperTail (paperPrefixLaw Bk) (tailFamilyFrom P4))) 6
      l.L₀ l.J (wrapCost l) l.jointConstant) :
    Target.SarkozyBound Target.epsPaper :=
  paper_powerSavingBound paperM0 paperTail (fun _ j => paperTail_prime j)
    (fun _ _ _ h => Subtype.ext h) (paperPrefixLaw Bk) (tailFamilyFrom P4)
    (paperPrefix_unif Bk) (paperPrefix_rp Bk).slot
    (fun q _ hq => tailFamilyFrom_unifp P4 q hq)
    (fun q _ hq => (tailFamilyFrom_rpp hW le_rfl
      (TailCorrCore.tailInputsValid hW hMR hFour) q hq).slot)
    (physicalTail_unit hW) hl e

/-- The ALLp block specification supplies the prefix atoms from the middle and
upper analytic inputs at the chosen partition. -/
theorem allp_powerSavingBound {cell : ℕ → ℕ}
    (hW : Target.Weil) (hMR : Target.MovingRoot) (hFour : Target.FourCycle)
    (A : BlockSpecPaper.PaperAnalyticInputs cell) {l : PrimitiveLedger} (hl : l.Bounds)
    (e : Param.ClosingEstimates params (prefixedFunctional paperM0 paperTail
      (paperLaw paperM0 paperTail
        (paperPrefixLaw (paperBlockAtomsOf hW (BlockSpecPaper.paperSpec hW A)))
        (tailFamilyFrom P4))) 6 l.L₀ l.J (wrapCost l) l.jointConstant) :
    Target.SarkozyBound Target.epsPaper :=
  physicalTail_powerSavingBound (paperBlockAtomsOf hW (BlockSpecPaper.paperSpec hW A))
    hW hMR hFour hl e

end Sarkozy.RecordInduction
