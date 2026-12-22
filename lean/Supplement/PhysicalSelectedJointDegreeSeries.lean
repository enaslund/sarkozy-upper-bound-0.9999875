module

public import Supplement.PhysicalSelectedJointMarkedPrices

/-! The complete conservative physical joint residual is bounded by its
degree series in the three physical totals. No per-site ratio remains. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair

open Filter Finset Function Sarkozy.TheoremC Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.MainAnchor
  Sarkozy.MainTarget Sarkozy.BlockSpecPaper Sarkozy.PartVLaws Sarkozy.PartV Sarkozy.Allocation Sarkozy.ClassData
  Sarkozy.FirstStagePaper Sarkozy.PartVRecords Sarkozy.MiddleComparison Sarkozy.MeanCredit2 Sarkozy.PaperNumbers ChosenMiddle

set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 1024
set_option maxRecDepth 8192
set_option linter.constructorNameAsVariable false

noncomputable def completedMarkedTerm (X V G : ℝ) (d : BlockDegrees) := open Classical in
  (if d.1=0 ∧ 2≤d.2.1 then (pairDegreeRate d.2.1 d.2.2/2)*(X^2*completedPattern X V G (d.1,d.2.1-2,d.2.2)) else 0)+
  (if OddFoldDegree d.1 ∧ 1≤d.2.1 then oddDegreeRate d.1 d.2.1 d.2.2*(X*completedPattern X V G (d.1,d.2.1-1,d.2.2)) else 0)

noncomputable def completedMiddleTerm (X V G : ℝ) (d : BlockDegrees) := open Classical in
  if EvenFoldDegree d.1 then evenDegreeRate d.1 d.2.1 d.2.2*completedPattern X V G d else completedMarkedTerm X V G d

noncomputable def physicalMiddleTotals (w : Target.Weil) : ℝ × ℝ × ℝ := open Classical in
  ((∑ b,physicalArmCharge w b),(∑ b,physicalInvariantCharge w b),(∑ b,physicalGenericCharge w b))

private theorem weighted_marked_bound {J : Type} [Fintype J] [DecidableEq J] (S : Finset J)
    (M₁ M₂ : J → ℝ) (A B c₁ c₂ : ℝ) (hA : 0≤A) (hB : 0≤B)
    (h₁ : (∑ s∈S,M₁ s)≤c₁) (h₂ : (∑ s∈S,M₂ s)≤c₂) :
    (∑ s∈S,(A*M₁ s+B*M₂ s))≤A*c₁+B*c₂ := by
  rw [sum_add_distrib,←mul_sum,←mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left h₁ hA) (mul_le_mul_of_nonneg_left h₂ hB)

private theorem degree_guard {J K : Type} [DecidableEq K] (S : Finset J) (p : J → K) (d : K) :
    ∀ s∈S.filter (fun s => p s=d),p s=d := by intro s hs;exact (mem_filter.mp hs).2

private theorem fibre_bound {J K : Type} [DecidableEq K] (S : Finset J) (p : J → K) (F : J → ℝ) (P : K → ℝ)
    (h : ∀ d,(∑ s∈S.filter (fun s => p s=d),F s)≤P d) : (∑ s∈S,F s)≤∑ d∈S.image p,P d := by
  rw [←sum_fiberwise_of_maps_to (s:=S) (t:=S.image p) (g:=p) (fun s hs => mem_image_of_mem _ hs)]
  exact sum_le_sum fun d _ => h d

attribute [local irreducible] fixedMiddlePatterns foldMask matchingMask genericMask scalarCoarsePrice coarseRawMonomial
  physicalArmCharge physicalInvariantCharge physicalGenericCharge completedPattern evenDegreeRate

private theorem fixed_degree_bound (w : Target.Weil) (d : BlockDegrees) :
    let S := fixedMiddlePatterns.filter fun s => patternDegrees s=d
    let X := physicalMiddleTotals w
    (∑ s∈S,scalarCoarsePrice w (coarseFlag (extendMiddle 0 s)) (extendMiddle 0 s))≤completedMiddleTerm X.1 X.2.1 X.2.2 d := by
  classical
  intro S X
  let x := physicalArmCharge w
  let v := physicalInvariantCharge w
  let g := physicalGenericCharge w
  let P := patternMonomial x v g
  let M := markedMonomial x v g
  let Z := fun s => scalarCoarsePrice w (coarseFlag (extendMiddle 0 s)) (extendMiddle 0 s)
  let k := d.1
  let n := d.2.1
  let j := d.2.2
  have hx (a) : 0 ≤ x a := (charge_positive w a).1
  have hv (a) : 0 ≤ v a := (charge_positive w a).2.1
  have hg (a) : 0 ≤ g a := (charge_positive w a).2.2
  have deg : ∀ s∈S,patternDegrees s=d := degree_guard fixedMiddlePatterns patternDegrees d
  change (∑ s∈S,Z s)≤_
  by_cases he : EvenFoldDegree k
  · rw [completedMiddleTerm,ite_eq_left he]
    let R (d : BlockDegrees) := evenDegreeRate d.1 d.2.1 d.2.2
    have hR : 0≤ R d := evenDegreeRate_nonneg he n j
    have term (s) (hs : s∈S) : Z s≤R d*P s := by
      have hd := (patternDegrees_extend 0 s).trans (deg s hs)
      have hk : (foldMask (extendMiddle 0 s)).card=k := congrArg (fun t : BlockDegrees => t.1) hd
      have h := actual_even_coarse_price w (extendMiddle 0 s) (by rw [hk];exact he)
      exact h.trans_eq (congrArg₂ (·*·) (congrArg R hd) (fixed_monomial w s))
    have H := sum_le_sum term
    rw [←mul_sum] at H
    have pm := marked_degree_bound x v g hx hv hg 0 S k n j deg
    simp only [markedMonomial,pow_zero,one_mul,Nat.sub_zero] at pm
    have step := mul_le_mul_of_nonneg_left pm hR
    change (∑ s∈S,Z s)≤R d*∑ s∈S,P s at H
    change R d*(∑ s∈S,P s)≤R d*completedPattern (∑ b,x b) (∑ b,v b) (∑ b,g b) d at step
    dsimp only [X,physicalMiddleTotals]
    exact H.trans step
  · rw [completedMiddleTerm,ite_eq_right he]
    let A := if k=0 ∧ 2≤n then pairDegreeRate n j/2 else 0
    let B := if OddFoldDegree k ∧ 1≤n then oddDegreeRate k n j else 0
    have hA : 0≤A := by dsimp only [A];split_ifs with hp <;> first | exact div_nonneg (pairDegreeRate_nonneg hp.2 _) (by norm_num) | exact le_rfl
    have hB : 0≤B := by dsimp only [B];split_ifs with hp <;> first | exact oddDegreeRate_nonneg hp.1 hp.2 _ | exact le_rfl
    have term (s) (hs : s∈S) : Z s=A*M 2 s+B*M 1 s := by
      have hd := deg s hs
      have hk : (foldMask s).card=k := congrArg (fun t : BlockDegrees => t.1) hd
      have h := fixed_non_even_price w s (by rw [hk];exact he)
      dsimp only at h
      rw [hd] at h
      change Z s=_ at h
      rw [h]
      dsimp only [A,B,k,n,j,M,x,v,g]
      split_ifs <;> simp
    rw [sum_congr rfl term]
    have hbound (r : ℕ) := marked_degree_bound x v g hx hv hg r S k n j deg
    have h := weighted_marked_bound S (M 2) (M 1) A B _ _ hA hB (hbound 2) (hbound 1)
    apply h.trans_eq
    dsimp only [A,B,k,n,j,completedMarkedTerm,physicalMiddleTotals,X,x,v,g]
    split_ifs <;> simp

/-- Only the three scalar totals and the finite set of possible degrees
remain after dropping the distinctness restrictions on the physical block
labels. Every repeated-label extension occurs at a nonnegative residual. -/
theorem fixedPhysicalSeries_le_completed (w : Target.Weil) :
    let X := physicalMiddleTotals w
    fixedPhysicalSeries w≤∑ d∈fixedMiddlePatterns.image patternDegrees,completedMiddleTerm X.1 X.2.1 X.2.2 d := by
  classical
  intro X
  exact fibre_bound fixedMiddlePatterns patternDegrees _ _ (fixed_degree_bound w)

theorem physicalScalarCompletion_of_degrees (w : Target.Weil) {free h : ℝ}
    (hnum : let X := physicalMiddleTotals w
      free+(∑ d∈fixedMiddlePatterns.image patternDegrees,completedMiddleTerm X.1 X.2.1 X.2.2 d)≤64*h) :
    PhysicalScalarCompletion (minimumComparisonRates w) free h :=
  physicalScalarCompletion_of_fixed w ((add_le_add_right (fixedPhysicalSeries_le_completed w) free).trans hnum)

end Sarkozy.RecordInduction.Selected.Repair
