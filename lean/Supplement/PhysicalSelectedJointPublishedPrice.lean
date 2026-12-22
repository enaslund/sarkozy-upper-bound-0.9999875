module

public import Supplement.PhysicalSelectedJointAssignedTotals

/-! A rational upper evaluation of the complete physical middle price at
the three outward-rounded charges of the published-exponent run. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.PublishedMiddlePrice

open Finset Sarkozy.MeanCredit Sarkozy.MeanCredit2 Sarkozy.ClassData

/-- Upper endpoints for the assigned arm, invariant, and generic totals.
Applying the certificate to a choice of physical records requires the three
corresponding charge inequalities. -/
def x : ℚ := 432067118774 / 10^12
def v : ℚ := 864379427367 / 10^12
def g : ℚ := 24212841 / 10^12
def u : ℚ := v+g
def z : ℚ := (1/(1+rhoHq))*u
def y : ℚ := sigmaQ*x

/-- The charge caps enclose every value in the public closing-input intervals.
Generic mass uses the upper outside endpoint minus the lower invariant endpoint. -/
theorem charge_bounds_of_enclosed {d : LedgerInputs.Channel → ℝ} (hd : LedgerInputs.Enclosed d) :
    d .arm ≤ (x : ℝ) ∧ d .invariant ≤ (v : ℝ) ∧ d .outside - d .invariant ≤ (g : ℝ) := by
  refine ⟨LedgerInputs.upper hd .arm x (by decide +kernel),
    LedgerInputs.upper hd .invariant v (by decide +kernel), ?_⟩
  have hg : (LedgerInputs.limits .outside).hi - (LedgerInputs.limits .invariant).lo ≤ g := by decide +kernel
  exact (sub_le_sub (hd .outside).2 (hd .invariant).1).trans (by exact_mod_cast hg)

def upperExp : ℚ := 237359015008726047657 / 10^20
def lowerExp : ℚ := 237359015008726047656 / 10^20
def lowerPolarExp : ℚ := 237221323459517712677 / 10^20

private theorem upper_exp : Real.exp (u:ℝ) ≤ (upperExp:ℝ) :=
  exp_le_of_ps (by decide +kernel) (by decide +kernel) (n:=28) (by decide) (by decide +kernel)

private theorem lower_exp : (lowerExp:ℝ) ≤ Real.exp (u:ℝ) :=
  le_exp_of_ps (by decide +kernel) (by decide +kernel) (n:=28) (by decide) (by decide +kernel)

private theorem lower_polar_exp : (lowerPolarExp:ℝ) ≤ Real.exp (z:ℝ) :=
  le_exp_of_ps (by decide +kernel) (by decide +kernel) (n:=28) (by decide) (by decide +kernel)

private def gross : ℚ :=
  ((wQ 12+wQ 13)/2)*x^2/2+(x^2+x^4/6+x^6/120)/4+
    pureFoldCostQ 2*x^2/2+pureFoldCostQ 4*x^4/24+pureFoldCostQ 6*x^6/720

private def meanLow : ℚ :=
  64*(x^2/(16*hStar^2)*((lowerPolarExp-1-z)/z^2))+
    x^2/2*bgQ (fun j => etaQ (j+2)) eta0 8 lowerExp v+
    (x*y+x*(y^3/6)+x*(y^5/120))*bgQ (fun j => zetaQ (j+1)) zeta0 8 lowerExp v+
    (y^2/2+y^4/24+y^6/720)*bgQ (fun j => rhoQ^j) 1 10 lowerExp v

private theorem meanLower : (meanLow:ℝ) ≤ meanValue x z y u v := by
  have hx : (0:ℝ)≤x := by exact_mod_cast (show (0:ℚ)≤x by decide +kernel)
  have hy : (0:ℝ)≤y := by exact_mod_cast (show (0:ℚ)≤y by decide +kernel)
  have hη : (0:ℝ)≤eta0 := by norm_num [eta0]
  have hζ : (0:ℝ)≤zeta0 := by norm_num [zeta0]
  simp only [meanLow,meanValue,bgVal,cast_bgQ,aEta,aZeta,aRho,Rat.cast_add,Rat.cast_mul,Rat.cast_sub,
    Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_one]
  gcongr <;> first | exact lower_exp | exact lower_polar_exp

/-- The sharp signed gross-minus-mean completion is below 23.03106471
in the unnormalized (64 times ledger) units. -/
theorem price_le : middleExponentialPrice (x:ℝ) (v:ℝ) (g:ℝ) ≤ 2303106471/100000000 := by
  have huv : (u:ℝ)=(v:ℝ)+g := by simp only [u,Rat.cast_add]
  have hez : (z:ℝ)=rH*((v:ℝ)+g) := by simp only [z,rH,Rat.cast_mul,huv]
  have hey : (y:ℝ)=(sigmaQ:ℝ)*x := by simp only [y,Rat.cast_mul]
  rw [middleExponentialPrice_eq,←hez,←hey,←huv]
  have hgross : (0:ℝ)≤gross := by exact_mod_cast (show (0:ℚ)≤gross by decide +kernel)
  have hg := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left upper_exp (by norm_num : (0:ℝ)≤63)) hgross
  have h := sub_le_sub hg meanLower
  have bound : ((63*upperExp*gross-meanLow:ℚ):ℝ) ≤ 2303106471/100000000 := by
    have hq := (Rat.cast_le (K:=ℝ)).mpr (show 63*upperExp*gross-meanLow≤2303106471/100000000 by decide +kernel)
    simpa only [Rat.cast_div,Rat.cast_ofNat] using hq
  apply le_trans _ bound
  push_cast
  simpa only [gross,Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat] using h

/-- At the published evaluation point, only the true-to-assigned
three total inequalities and the remaining signed freedom need pricing. -/
theorem physical_completion (w : Target.Weil) {free h : ℝ}
    (hx : (physicalMiddleTotals w).1≤(x:ℝ)) (hv : (physicalMiddleTotals w).2.1≤(v:ℝ))
    (hg : (physicalMiddleTotals w).2.2≤(g:ℝ)) (hfree : free+2303106471/100000000≤64*h) :
    PhysicalScalarCompletion (minimumComparisonRates w) free h := by
  exact physicalScalarCompletion_of_assigned w hx hv hg ((add_le_add_right price_le free).trans hfree)

open ChosenMiddle

/-- At the published charges the signed comparison gets the exact remaining
budget after the certified middle price is deducted. This supplies the
separated allocation alternative of the selected main theorem. -/
theorem separated_of_signed {w : Target.Weil} {m : Target.MovingRoot} {f : Target.FourCycle}
    {A : LocalInputs} (U : UpperRecordInputs w A) (grams : FoldGrams w A) {d : LedgerInputs.Channel → ℝ}
    (K : ComplementBounds (prefixOnly (blockRefinement (refinementOfMiddle
      (U.toPrefix (hMR := m) (hFour := f) prices)
      (signedMiddleRefinements (hMR := m) (hFour := f) U (sideInputs w A grams))))) d)
    {spectral : Bool} (h : ℝ)
    (hx : (physicalMiddleTotals w).1 ≤ (x : ℝ)) (hv : (physicalMiddleTotals w).2.1 ≤ (v : ℝ))
    (hg : (physicalMiddleTotals w).2.2 ≤ (g : ℝ))
    (signed : PhysicalSignedComparison U grams
      (transferSingletonBounds U grams (blockRefinement_middle
        (signedMiddleRefinements (hMR := m) (hFour := f) U (sideInputs w A grams))) K)
      spectral (minimumComparisonRates w) (64*h-2303106471/100000000)) :
    SeparatedPhysicalBlockBound U grams K spectral h :=
  ⟨minimumComparisonRates w, _, signed, physical_completion w hx hv hg (sub_add_cancel ..).le⟩

end Sarkozy.RecordInduction.Selected.Repair.PublishedMiddlePrice
