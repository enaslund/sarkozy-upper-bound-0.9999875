module

public import Supplement.SelectedHistogramBitSieveOdd

/-! Check the small trial divisors in bounded intervals and concatenate their
lists. This avoids one reduction through tens of thousands of successive
range increments. -/

@[expose] public section
namespace Sarkozy.PaperNumbers.HistogramReplay.BitSieve

def baseFactor : ℕ := 0x11c8e0cb0ffcd9e30245122d9a76b6614603ecf00da6ccb9c2c69ce857024693a89210c37edfa1ad346b9f7e84efabca5c6855ab5d9811eee351c5cc1dac3616dcdc3648c9402f4da3c12b5dd7150e8865ead31715f5deedeb6ec5a8a5a982b9d124bf4e5a3c54bb794181fe182a98ea3fb8e644c8038965babb364f3dcc7ddddfaacb4039f65866d09df121d9d09b1d8e801a3c8dc3116a391efc3bb7f19ab5249c744ba7c43a59348d59f4dc80a23bb6bdebe92dc48821ba480000000000000000000000000000000000000000000000000000000000000000
def smallWheel : ℕ := 0x88886ffdb344692

theorem baseFactor_eq : baseFactor = Nat.factorialBinarySplitting 263 := by decide +kernel
theorem wheel_dvd_base : smallWheel ∣ baseFactor := by decide +kernel

def trialPrimes (m : ℕ) : List ℕ :=
  (List.range' 3 (m-2)).filter fun d => if d ≤ 263 then decide d.Prime
    else decide (d.Coprime smallWheel) && decide (d.Coprime baseFactor)

theorem trialPrimes_eq (m : ℕ) : trialPrimes m = divisors m := by
  apply List.filter_congr
  intro d _
  split
  · rfl
  · rw [← baseFactor_eq]
    by_cases h : d.Coprime baseFactor
    · rw [decide_eq_true h,decide_eq_true (h.of_dvd_right wheel_dvd_base),Bool.true_and]
    · rw [decide_eq_false h,Bool.and_false]


def trialSlice (lo n : ℕ) : List ℕ :=
  (List.range' lo n).filter fun d => if d ≤ 263 then decide d.Prime
    else decide (d.Coprime smallWheel) && decide (d.Coprime baseFactor)

structure TrialBlock (lo n : ℕ) where
  values : List ℕ
  checked : values = trialSlice lo n

def TrialBlock.join {lo a b : ℕ} (x : TrialBlock lo a) (y : TrialBlock (lo+a) b) :
    TrialBlock lo (a+b) := ⟨x.values ++ y.values,by
  rw [x.checked,y.checked,trialSlice,trialSlice,trialSlice,← List.filter_append,List.range'_append_1]⟩

theorem TrialBlock.complete {m : ℕ} (block : TrialBlock 3 (m-2)) : block.values = divisors m :=
  block.checked.trans (trialPrimes_eq m)

end Sarkozy.PaperNumbers.HistogramReplay.BitSieve
