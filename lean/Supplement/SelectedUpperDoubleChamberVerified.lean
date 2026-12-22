module

public import Supplement.SelectedUpperDoubleChamberCaps
public import Supplement.SelectedUpperLL10Verified

/-! Every nonroot physical chamber cut satisfies both published class-three
envelopes at its active anchor. -/
@[expose] public section

namespace Sarkozy.RecordInduction.UpperPrime.DoubleChamber

open Sarkozy.UpperCapsPaper

theorem nonroot (w : Target.Weil) (f : Target.FourCycle) : NonrootPrimeEstimates := by
  apply Chamber.remaining_to_full w f
  intro k hk he hf p _ hp3 hlo
  have ha : ((2^47:ℕ):ℚ) = (nonroot47 k).anchor := by cases k <;> first | decide +kernel | contradiction
  have hb : ((2^48:ℕ):ℚ) = (nonroot48 k).anchor := by cases k <;> first | decide +kernel | contradiction
  have hRa := congrArg (fun x : ℚ => (x:ℝ)) ha
  have hRb := congrArg (fun x : ℚ => (x:ℝ)) hb
  push_cast at hRa hRb
  have hp : 2^47 ≤ p := by exact_mod_cast hRa.le.trans hlo
  split_ifs with h48
  · have hi : 2^48 ≤ p := by exact_mod_cast hRb.le.trans h48
    cases k with
    | EL21 => exact selected_cap .el true w f hp3 hi
    | FL21 => exact selected_cap .fl true w f hp3 hi
    | LL10 => exact LL10.selected_cap true w f hp3 hi
    | _ => contradiction
  · cases k with
    | EL21 => exact selected_cap .el false w f hp3 hp
    | FL21 => exact selected_cap .fl false w f hp3 hp
    | LL10 => exact LL10.selected_cap false w f hp3 hp
    | _ => contradiction

end Sarkozy.RecordInduction.UpperPrime.DoubleChamber
