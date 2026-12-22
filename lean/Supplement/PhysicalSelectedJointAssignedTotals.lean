module

public import Supplement.PhysicalSelectedJointExponentialSeries

/-! The retained mean is already removed in every nonnegative degree
rate. Thus conservative bounds on the three physical totals can be used
in the closed price without subtracting an unproved mean lower bound. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair

open Finset Sarkozy.MeanCredit2

set_option exponentiation.threshold 1024
set_option maxRecDepth 8192
attribute [local irreducible] fixedMiddlePatterns physicalMiddleTotals

private theorem completed_pattern_mono {X V G x v g : ℝ} (hX : 0≤X) (hV : 0≤V) (hG : 0≤G)
    (hx : X≤x) (hv : V≤v) (hg : G≤g) (d : BlockDegrees) :
    completedPattern X V G d≤completedPattern x v g d := by
  have hx₀ := hX.trans hx
  have hv₀ := hV.trans hv
  have hg₀ := hG.trans hg
  unfold completedPattern
  gcongr

theorem completedMiddleTerm_mono {X V G x v g : ℝ} (hX : 0≤X) (hV : 0≤V) (hG : 0≤G)
    (hx : X≤x) (hv : V≤v) (hg : G≤g) (d : BlockDegrees) :
    completedMiddleTerm X V G d≤completedMiddleTerm x v g d := by
  have hm := completed_pattern_mono hX hV hG hx hv hg
  have hp (e : BlockDegrees) : 0≤completedPattern X V G e := by unfold completedPattern;positivity
  unfold completedMiddleTerm
  by_cases he : EvenFoldDegree d.1
  · simp only [he,ite_true]
    exact mul_le_mul_of_nonneg_left (hm d) (evenDegreeRate_nonneg he _ _)
  · simp only [he,ite_false,completedMarkedTerm]
    apply add_le_add
    · split_ifs with hpair
      · exact mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ hX hx 2) (hm _) (hp _) (sq_nonneg _))
          (div_nonneg (pairDegreeRate_nonneg hpair.2 _) (by norm_num))
      · exact le_rfl
    · split_ifs with hodd
      · exact mul_le_mul_of_nonneg_left (mul_le_mul hx (hm _) (hp _) (hX.trans hx))
          (oddDegreeRate_nonneg hodd.1 hodd.2 _)
      · exact le_rfl

/-- Physical scalar completion from three bounds on the actual block totals
and a single evaluation of the closed price. -/
theorem physicalScalarCompletion_of_assigned (w : Target.Weil) {x v g free h : ℝ}
    (hx : (physicalMiddleTotals w).1≤x) (hv : (physicalMiddleTotals w).2.1≤v)
    (hg : (physicalMiddleTotals w).2.2≤g)
    (hnum : free+middleExponentialPrice x v g≤64*h) :
    PhysicalScalarCompletion (minimumComparisonRates w) free h := by
  classical
  let T := physicalMiddleTotals w
  obtain ⟨hX,hV,hG⟩ := physicalMiddleTotals_nonneg w
  let S := fixedMiddlePatterns.image patternDegrees
  have b : (∑ d∈S,completedMiddleTerm T.1 T.2.1 T.2.2 d)≤∑ d∈S,completedMiddleTerm x v g d :=
    sum_le_sum fun d _ => completedMiddleTerm_mono hX hV hG hx hv hg d
  exact physicalScalarCompletion_of_fixed w ((add_le_add_right ((fixedPhysicalSeries_le_completed w).trans
    (b.trans (degreeSeries_le_exponential S x v g (hX.trans hx) (hV.trans hv) (hG.trans hg)))) free).trans hnum)

end Sarkozy.RecordInduction.Selected.Repair
