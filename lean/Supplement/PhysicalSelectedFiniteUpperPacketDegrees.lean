module

public import Supplement.PhysicalSelectedFiniteUpperFixedPatterns
public import Supplement.PhysicalSelectedJointDegreeSeries
import all Supplement.PhysicalSelectedJointMarkedPrices
import all Supplement.PhysicalSelectedJointDegreeSeries

/-! Each nonempty-upper packet has a nonnegative residual coefficient at
its actual fold, matching and generic degrees. Repetition of middle labels
then gives a bound in the three physical totals of the manuscript. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.FiniteUpper

open Filter Finset Sarkozy.Allocation Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.TheoremC Sarkozy.BlockSpecPaper
  Sarkozy.FirstStagePaper Sarkozy.MainAnchor Sarkozy.BlockAnchor Sarkozy.CancellationSteps Sarkozy.MainTarget
  Sarkozy.RecordExpansion Sarkozy.RecordExpansion.Choice Sarkozy.BlockFrame Sarkozy.PartVRecords Sarkozy.Functional
  Sarkozy.TheoremCBlock Sarkozy.BracketEnergy Sarkozy.MiddleRefinement Sarkozy.DensityChain2 Sarkozy.DensityChain
  Sarkozy.IndexSupport Sarkozy.FourierArithmetic Sarkozy.EnvelopeInputs Sarkozy.RecordInduction.BlockClosing
  Sarkozy.RecordInduction.Production Sarkozy.EnvelopeEnergiesPaper Sarkozy.DensityFibre Sarkozy.Structured ChosenMiddle

set_option maxRecDepth 16384
set_option linter.constructorNameAsVariable false
set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 1024

open Classical

open Sarkozy.ClassData Sarkozy.MeanCredit2 Sarkozy.PaperNumbers

noncomputable def upperDegreeRate (sk : ℕ) (d : BlockDegrees) : ℝ :=
  63-(sigmaQ:ℝ)^d.1*(if Even (sk+d.1) then
    (if d.2.2=0 ∧ d.2.1≤10 then (rhoQ:ℝ)^d.2.1 else 1)
    else (if d.2.2=0 ∧ 1≤d.2.1 ∧ d.2.1≤9 then (zetaQ d.2.1:ℝ) else (zeta0:ℝ)))

theorem upperDegreeRate_nonneg (sk : ℕ) (d : BlockDegrees) : 0 ≤ upperDegreeRate sk d := by
  have h := parity_gates d.1 d.2.1 (d.2.2=0)
  unfold upperDegreeRate
  split <;> exact sub_nonneg.mpr (by first | exact h.1.le | exact h.2.le)

private theorem generic_degree {J : Type} [Fintype J] (s : J → MeanSupport.Coarse) :
    MeanSupport.coarseCount (coarseFlag s) s .generic=(genericMask s).card := by
  apply congrArg card
  ext a
  simp only [coarseFlag,genericMask,mem_filter,mem_univ,true_and,Bool.and_eq_true_iff,decide_eq_true_eq,beq_iff_eq]
  cases h : s a <;> simp

private theorem rate_algebra (same : Prop) [Decidable same] (f m a b r z mult sites : ℝ) :
    (63*(f*m*(if same then 1 else a))-(if same then r*m else m*(z*a))*(b*f))*mult*sites =
      (63-b*(if same then r else z))*(mult*(f*m)*sites)*(if same then 1 else a) := by
  by_cases h : same <;> simp only [h,ite_true,ite_false] <;> ring

private def markPrice (sk k : ℕ) (a : ℝ) := if Even (sk+k) then 1 else a

private noncomputable def meanPrice (sk k n g : ℕ) (m a : ℝ) :=
  if Even (sk+k) then (if g=0 ∧ n≤10 then (rhoQ:ℝ)^n else 1)*m
  else m*((if g=0 ∧ 1≤n ∧ n≤9 then (zetaQ n:ℝ) else (zeta0:ℝ))*a)

private theorem count_algebra (sk k n g : ℕ) (f m a mult sites : ℝ) :
    (63*(f*m*markPrice sk k a)-meanPrice sk k n g m a*((sigmaQ:ℝ)^k*f))*mult*sites =
      upperDegreeRate sk (k,n,g)*(mult*(f*m)*sites)*markPrice sk k a :=
  rate_algebra (Even (sk+k)) f m a ((sigmaQ:ℝ)^k)
    (if g=0 ∧ n≤10 then (rhoQ:ℝ)^n else 1)
    (if g=0 ∧ 1≤n ∧ n≤9 then (zetaQ n:ℝ) else (zeta0:ℝ)) mult sites

private theorem scalar_term (w : Target.Weil) (sk : ℕ) {L : ℕ} (s : ScaleAtom L → MeanSupport.Coarse) :
    middlePacketPrice w sk (coarseFlag s) s = upperDegreeRate sk (patternDegrees s)*coarseRawMonomial w s*
      (if Even (sk+(foldMask s).card) then 1 else firstSum (relativeMatching w s)) := by
  let flag := coarseFlag s
  let k := (foldMask s).card
  let n := (matchingMask s).card
  let g := (genericMask s).card
  let m := meanMatchingProduct w L s true
  let a := firstSum (relativeMatching w s)
  have hk : MeanSupport.coarseCount flag s .fold=k := coarseCount_fold _ _ ((fitting_iff_flag flag s).mpr rfl)
  have hg : MeanSupport.coarseCount flag s .generic=g := generic_degree s
  have mean : parityCoefficient w sk flag s=meanPrice sk k n g m a := by
    change meanPrice sk (MeanSupport.coarseCount flag s .fold) n (MeanSupport.coarseCount flag s .generic) m a=_
    rw [hk,hg]
  have comparison : unframedRate w sk flag s=rawMeanPrice w s*markPrice sk k a := by
    change rawMeanPrice w s*markPrice sk (MeanSupport.coarseCount flag s .fold) a=_
    rw [hk]
  rw [middlePacketPrice,parityRate,comparison,mean,foldFactor_product]
  exact count_algebra sk k n g (foldRawPrice w s) m a ((2:ℝ)^(k+n)) (∏ b∈activeMask flag,scalarSiteFactor w s b)

attribute [local irreducible] foldMask matchingMask genericMask coarseRawMonomial middlePacketPrice
  physicalArmCharge physicalInvariantCharge physicalGenericCharge allFixedMiddlePatterns upperDegreeRate

theorem fixed_packet_degree (w : Target.Weil) (sk : ℕ) (s : Blk → MeanSupport.Coarse) :
    let d := patternDegrees s
    middlePacketPrice w sk (coarseFlag (extendMiddle 0 s)) (extendMiddle 0 s)=
      upperDegreeRate sk d * markedMonomial (physicalArmCharge w) (physicalInvariantCharge w) (physicalGenericCharge w)
        (if Even (sk+d.1) then 0 else 1) s := by
  intro d
  have deg := patternDegrees_extend 0 s
  have folds : (foldMask (extendMiddle 0 s)).card=d.1 := congrArg (fun u : BlockDegrees => u.1) deg
  rw [scalar_term,deg,folds,fixed_monomial,(fixed_ratios w s).1]
  by_cases h : Even (sk+d.1)
  · simp only [h,ite_true,mul_one,markedMonomial]
    rfl
  · rw [ite_eq_right h,ite_eq_right h,marked_one_eq _ _ _ _ (physical_arm_as_mark w)]
    ring

private theorem empty_mark {J : Type} [Fintype J] [DecidableEq J] (x v g : J → ℝ)
    (s : J → MeanSupport.Coarse) (h : (matchingMask s).card=0) : markedMonomial x v g 1 s=0 := by
  simp [markedMonomial,card_eq_zero.mp h]

noncomputable def completedUpperTerm (sk : ℕ) (X V G : ℝ) (d : BlockDegrees) :=
  upperDegreeRate sk d * (if Even (sk+d.1) then completedPattern X V G d
    else if d.2.1=0 then 0 else X*completedPattern X V G (d.1,d.2.1-1,d.2.2))

private theorem completed_marks {J : Type} [Fintype J] [DecidableEq J] (S : Finset (J → MeanSupport.Coarse))
    (x v g : J → ℝ) (hx : ∀ a,0≤x a) (hv : ∀ a,0≤v a) (hg : ∀ a,0≤g a)
    (sk : ℕ) (d : BlockDegrees) (hd : ∀ s∈S,patternDegrees s=d) :
    (∑ s∈S,markedMonomial x v g (if Even (sk+d.1) then 0 else 1) s) ≤
      (if Even (sk+d.1) then completedPattern (∑ a,x a) (∑ a,v a) (∑ a,g a) d
        else if d.2.1=0 then 0 else (∑ a,x a)*completedPattern (∑ a,x a) (∑ a,v a) (∑ a,g a) (d.1,d.2.1-1,d.2.2)) := by
  by_cases e : Even (sk+d.1)
  · simp only [ite_eq_left e]
    simpa only [pow_zero,one_mul,Nat.sub_zero] using marked_degree_bound x v g hx hv hg 0 S d.1 d.2.1 d.2.2 hd
  · simp only [ite_eq_right e]
    by_cases n : d.2.1=0
    · rw [ite_eq_left n]
      refine le_of_eq (sum_eq_zero ?_)
      intro s hs
      apply empty_mark
      exact (congrArg (fun u : BlockDegrees => u.2.1) (hd s hs)).trans n
    · rw [ite_eq_right n]
      simpa only [pow_one] using marked_degree_bound x v g hx hv hg 1 S d.1 d.2.1 d.2.2 hd

private theorem degree_bound (w : Target.Weil) (sk : ℕ) (d : BlockDegrees) :
    let X := physicalMiddleTotals w
    let S := allFixedMiddlePatterns.filter (fun s => patternDegrees s=d)
    (∑ s∈S,middlePacketPrice w sk (coarseFlag (extendMiddle 0 s)) (extendMiddle 0 s)) ≤
      completedUpperTerm sk X.1 X.2.1 X.2.2 d := by
  intro X S
  let x := physicalArmCharge w
  let v := physicalInvariantCharge w
  let g := physicalGenericCharge w
  let r := if Even (sk+d.1) then 0 else 1
  have hd : ∀ s∈S,patternDegrees s=d := degree_guard allFixedMiddlePatterns patternDegrees d
  have term (s) (hs : s∈S) : middlePacketPrice w sk (coarseFlag (extendMiddle 0 s)) (extendMiddle 0 s)=
      upperDegreeRate sk d*markedMonomial x v g r s := by
    simpa only [hd s hs] using fixed_packet_degree w sk s
  rw [sum_congr rfl term,←mul_sum,completedUpperTerm]
  dsimp only [X,physicalMiddleTotals]
  exact mul_le_mul_of_nonneg_left (completed_marks S x v g (fun b => (charge_positive w b).1)
    (fun b => (charge_positive w b).2.1) (fun b => (charge_positive w b).2.2) sk d hd) (upperDegreeRate_nonneg sk d)

theorem fixedUpperParityPrice_le_degrees (w : Target.Weil) (sk : ℕ) :
    let X := physicalMiddleTotals w
    fixedUpperParityPrice w sk ≤ ∑ d∈allFixedMiddlePatterns.image patternDegrees,completedUpperTerm sk X.1 X.2.1 X.2.2 d := by
  intro X
  exact fibre_bound allFixedMiddlePatterns patternDegrees _ _ (degree_bound w sk)

end Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
