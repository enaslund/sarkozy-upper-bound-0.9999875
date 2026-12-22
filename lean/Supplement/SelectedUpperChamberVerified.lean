module

public import Supplement.SelectedUpperChamberLower
public import Supplement.SelectedUpperChamberClassBounds
public import Supplement.SelectedOperatorReduction
public import Sarkozy.DLK.Basic

/-! Both physical prime estimates for EL11 and FL11, at their two printed
anchors, and the remaining upper nonroot input after these four rows. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.Chamber

open Sarkozy.SpectralC Sarkozy.SpectralD Sarkozy.Spectral Sarkozy.Labellings Sarkozy.Extraction Sarkozy.UpperCapsPaper
open scoped InnerProductSpace

variable (c : Kind) {p : ℕ} [Fact p.Prime]

theorem err_form (hp : 2^46 ≤ p) (hW : WeilBound (ZMod p)) (h4 : FourCycleBound p)
    (hne : (injLabellings (ZMod p) (data c).G).Nonempty) (v u : Space p) :
    |⟪v,Cx.nsOp (data c) hne u-Cx.collOp (data c) hne u⟫_ℝ| ≤ ((errPrice c:ℝ)/(p:ℝ))*(‖v‖*‖u‖) := by
  have he := (norm_sub_le _ _).trans (add_le_add (Certificate.nonstar_count c hp hW h4 hne u)
    (collision_count c hp hW hne u))
  refine (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left he (norm_nonneg _)).trans_eq ?_)
  unfold errPrice
  push_cast
  ring

theorem selected_cap (hi : Bool) (w : Target.Weil) (f : Target.FourCycle) (hp3 : p%4=3)
    (hp : anchor hi ≤ p) : CapPrime (cutCap c) (row c hi).g (row c hi).B p := by
  have h46 := (anchor46 hi).trans hp
  have hW := weilBound_of_target w p (by omega)
  have h4 := DLK.fourCycleBound f (p:=p) (by omega)
  have both (hne : (injLabellings (ZMod p) (data c).G).Nonempty) (v : Space p) :=
    And.intro (lower_of_error c hi hp hp3 hW hne (err_form c h46 hW h4 hne) v)
      (positive_of_error c hi hp hW hne (err_form c h46 hW h4 hne) v)
  cases c <;> exact both

/-- The active nonroot hypothesis now ranges over FL21, EL21 and LL10. -/
def RemainingNonrootPrimeEstimates : Prop :=
  ∀ c : Cap, c ≠ .LL20 → c ≠ .EL11 → c ≠ .FL11 → ∀ (p : ℕ) [Fact p.Prime],
    p % 4 = 3 → ((nonroot47 c).anchor : ℝ) ≤ p →
    if ((nonroot48 c).anchor : ℝ) ≤ p then CapPrime c (nonroot48 c).g (nonroot48 c).B p
    else CapPrime c (nonroot47 c).g (nonroot47 c).B p

theorem remaining_to_full (w : Target.Weil) (f : Target.FourCycle)
    (rest : RemainingNonrootPrimeEstimates) : NonrootPrimeEstimates := by
  have selected (k : Kind) (p : ℕ) [Fact p.Prime] (hp3 : p%4=3)
      (hlo : ((nonroot47 (cutCap k)).anchor:ℝ) ≤ p) :
      if ((nonroot48 (cutCap k)).anchor:ℝ) ≤ p then CapPrime (cutCap k) (nonroot48 (cutCap k)).g (nonroot48 (cutCap k)).B p
      else CapPrime (cutCap k) (nonroot47 (cutCap k)).g (nonroot47 (cutCap k)).B p := by
    split_ifs with hhi
    · apply selected_cap k true w f hp3
      have ha : anchor true = (nonroot48 (cutCap k)).anchor := by cases k <;> decide +kernel
      have hR := congrArg (fun x : ℚ => (x:ℝ)) ha
      push_cast at hR
      exact_mod_cast hR.le.trans hhi
    · apply selected_cap k false w f hp3
      have ha : anchor false = (nonroot47 (cutCap k)).anchor := by cases k <;> decide +kernel
      have hR := congrArg (fun x : ℚ => (x:ℝ)) ha
      push_cast at hR
      exact_mod_cast hR.le.trans hlo
  intro k hk p _ hp3 hlo
  by_cases he : k = .EL11
  · subst k
    exact selected .el p hp3 hlo
  by_cases hf : k = .FL11
  · subst k
    exact selected .fl p hp3 hlo
  exact rest k hk he hf p hp3 hlo

end Sarkozy.RecordInduction.UpperPrime.Chamber
