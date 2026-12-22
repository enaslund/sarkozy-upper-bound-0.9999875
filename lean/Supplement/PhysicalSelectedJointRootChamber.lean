module

public import Supplement.PhysicalSelectedJointRootReference

/-! The two tilted root shapes have equal actual half laws at both fold
chambers. This gives the contraction on the actual integer-set energy. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle

open Finset Function Sarkozy.TheoremC Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor
  Sarkozy.MainAnchor Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.PartV Sarkozy.PaperFrame Sarkozy.DensityFibre
  Sarkozy.BlockSpecPaper Sarkozy.RecordInduction.BlockClosing Sarkozy.RecordInduction.Production
  Sarkozy.BracketEnergy Sarkozy.EnvelopeEnergiesPaper Sarkozy.FourierArithmetic Sarkozy.Structured
  Sarkozy.EnvelopeSteps Sarkozy.Comparison Sarkozy.RecordExpansion Sarkozy.OpsVariance Sarkozy.Variance
  Sarkozy.TheoremCBlock Sarkozy.MainFinal Sarkozy.DensityUpgrade Sarkozy.SignedComponents
  Sarkozy.FirstStagePaper Sarkozy.MiddleRecords Sarkozy.PartVRecords Sarkozy.FiveType Sarkozy.Labellings

private def foldSymmetry (j : Fin 2) : Fin 6 := ![4,3] j

private theorem foldReflection (j : Fin 2) (v : ZMod 6 × Fin 2) :
    reflectionMap (Fin 2) (2*foldCutA j-1) v = g6Vert (foldSymmetry j) v := by
  obtain ⟨u,l⟩ := v
  fin_cases j <;> fin_cases u <;> rfl

variable {ι : Type} [Fintype ι] [DecidableEq ι] (pr : ι → ℕ) [∀ k,Fact (pr k).Prime] (hn : MiddleNonempty pr)

private theorem root_g6 (s : Root) (k : Fin 6) (y : ZMod 6 × Fin 2 → PartV.BlockLabel pr) :
    (s.law pr hn).weight (y ∘ g6Vert k) = (s.law pr hn).weight y := by
  have h : (objLaw (s.law pr hn)).weight (curryObj y ∘ g6 k) = (objLaw (s.law pr hn)).weight (curryObj y) := by
    cases s with
    | uniform => exact objLaw_root_inv pr hn.L2 k _
    | individual u => exact objLaw_individualRoot_inv pr u hn.L2 k _
    | coherent => exact objLaw_coherentRoot_inv pr _ CoherentDictionary.dictionary39_invariant _ (by norm_num : (0:ℚ)<1/100) hn.L2 k _
  rw [objLaw_weight,objLaw_weight] at h
  exact h

/-- Both native fold reflections exchange the two actual root half marginals,
including at the individual-square and coherent tilts. -/
theorem physical_root_halves (s : Root) (j : Fin 2) :
    let μ := midComponent (middleBlockFieldLaws pr hn (s.law pr hn)) OpsVariance.rootIdx
    let c := firstChamberCut (foldCutA j)
    minusMarginal c μ.weight = plusMarginal c μ.weight := by
  intro μ c
  funext x
  change (∑ z,if (fun v : c.Half => z (c.flip v.val))=x then (emit (s.law pr hn) (midEmission (PType.L.pat ()))).weight z else 0) =
    ∑ z,if (fun v : c.Half => z v.val)=x then (emit (s.law pr hn) (midEmission (PType.L.pat ()))).weight z else 0
  rw [marg_emit_eq,marg_emit_eq]
  have he (y : ZMod 6 × Fin 2 → PartV.BlockLabel pr) :
      (fun v : c.Half => (y ∘ midEmission (PType.L.pat ())) (c.flip v.val)) =
      fun v : c.Half => ((y ∘ g6Vert (foldSymmetry j)) ∘ midEmission (PType.L.pat ())) v.val := by
    funext v
    exact congrArg y (foldReflection j (midEmission (PType.L.pat ()) v.val))
  let f (y : ZMod 6 × Fin 2 → PartV.BlockLabel pr) : ℝ :=
    if (fun v : c.Half => (y ∘ midEmission (PType.L.pat ())) v.val)=x then 1 else 0
  calc _ = (s.law pr hn).expect (fun y => f (y ∘ g6Vert (foldSymmetry j))) :=
         (s.law pr hn).expect_congr (fun y => congrArg (fun t => if t=x then (1:ℝ) else 0) (he y))
       _ = _ := expect_comp_of_weight _ (g6Vert (foldSymmetry j)) (root_g6 pr hn s _) f

private theorem insertion_contraction {J : Type} [Fintype J] [DecidableEq J] {X : J → Type}
    [∀ j,Fintype (X j)] [∀ j,DecidableEq (X j)] (c : ReflectionCut Slot) (O : ∀ j,SlotMeasure (X j))
    (a : J) (hO : ∀ b,c.Positive (O b)) (F : (∀ j,X j) → ℝ) (u : FiniteLaw (Slot → X a))
    (hm : minusMarginal c u.weight = plusMarginal c u.weight) :
    insertionEnergy O a F (signedIntegral u.weight) ≤ insertionEnergy O a F (c.diagonalLaw (plusMarginal c u.weight)) := by
  let D := c.diagonalLaw (plusMarginal c u.weight)
  have hb := bracket_diagonal_marginals c u.nonneg
  rw [hm] at hb
  have hbr (b) : c.Bracket (Function.update O a D b) (Function.update O a (signedIntegral u.weight) b) (Function.update O a D b) := by
    by_cases h : b=a
    · subst b; simpa only [Function.update_self] using hb
    · simpa only [Function.update_of_ne h] using (hO b).bracket_self
  have h := abs_energy_le_of_brackets hbr F
  have hnn := (ReflectionCut.Positive.tensor (fun b => (hbr b).1)).diagonal_nonneg F
  rw [Real.mul_self_sqrt hnn] at h
  exact (le_abs_self _).trans h

private theorem insertion_domination {J : Type} [Fintype J] [DecidableEq J] {X : J → Type}
    [∀ j,Fintype (X j)] [∀ j,DecidableEq (X j)] (c : ReflectionCut Slot) (O : ∀ j,SlotMeasure (X j))
    (a : J) (hO : ∀ b,c.Positive (O b)) (F : (∀ j,X j) → ℝ) {ν lam : (c.Half → X a) → ℝ} {M : ℝ}
    (hm : ∀ x,ν x ≤ M*lam x) :
    insertionEnergy O a F (c.diagonalLaw ν) ≤ M*insertionEnergy O a F (c.diagonalLaw lam) :=
  energy_diagonal_le_of_le c O a (fun k _ => hO k) hm F

local notation "blocks" => paperAtomMap blockMap
local notation "Fₗ" => blockLift paperM0 blocks paperTail

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A) {G : Refinement (U.toPrefix (hMR := hMR) (hFour := hFour) prices).toFamily}
  {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (I := (U.toPrefix (hMR := hMR) (hFour := hFour) prices).toFamily)
    (prefixOnly (I := U.toPrefix (hMR := hMR) (hFour := hFour) prices) G) d)

/-- The pointwise comparison uses only the true one-block half densities. The
geometric contraction and the identification of the old fold are proved. -/
theorem physical_chamber_pointwise (L : ℕ) (B : Finset ℤ) (b : Blk) (i : Fin 33) (hn : MiddleNonempty (primes b))
    (j : Fin 2) (M : ℝ) :
    let a : ScaleAtom L := .inl (.inr b)
    let c := firstChamberCut (foldCutA j)
    let R := oldRootMeasure i hn
    let P := oldFold b i hn j
    (∀ x,halfMarginalPlus c R x ≤ M*halfMarginalPlus c P x) →
    oneBlockEnergy H L B a R ≤ M*oneBlockEnergy H L B a P := by
  intro a c R P hm
  let O := (productionData H).R.law paperTail L
  let μ := midComponent (middleBlockFieldLaws (primes b) hn ((root i).law _ hn)) OpsVariance.rootIdx
  have hO (k : ScaleAtom L) : c.Positive (O k) := (productionData H).law_positive (isFamilyCut_fold j) L k
  have h₁ := insertion_contraction (X := BlockFrame.BlockLabel paperM0 blocks paperTail L) c O a hO (Fₗ L B) μ
    (physical_root_halves (primes b) hn (root i) j)
  have hP : IsDiagonalAt c P := isDiagonalAt_fold _ j
  have he : P = c.diagonalLaw (halfMarginalPlus c P) := eq_diagonalLaw_of_isDiagonalAt c hP
  have hp : plusMarginal c μ.weight = halfMarginalPlus c R := (UpperComparison.halfMarginalPlus_signedIntegral c μ.weight).symm
  rw [hp] at h₁
  have h₂ := insertion_domination (X := BlockFrame.BlockLabel paperM0 blocks paperTail L) c O a hO (Fₗ L B) hm
  rw [←he] at h₂
  exact h₁.trans h₂

end Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle
