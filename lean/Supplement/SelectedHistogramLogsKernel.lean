module

public import Sarkozy.PaperNumbers.BinData
public import Mathlib.Data.List.Forall2

/-! Natural arithmetic for checking the recorded logarithmic bin weights. -/

@[expose] public section

namespace Sarkozy.RecordInduction.Selected.StagePrice.HistLogs

/-- The least common multiple of the odd integers from 1 through 43. -/
def common : ℕ := 294362129962575675

def natSum (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => natSum f k + f k

/-- Numerator of the 22-term odd-power polynomial with denominator
`common * y^44`. All bin checks consequently use only natural arithmetic. -/
def numerator (x y : ℕ) : ℕ :=
  natSum (fun i => x^(2*i+1) * (common/(2*i+1)) * y^(44-(2*i+1))) 22

def factor (n : ℕ) := 2^n.log2

def denominator (n : ℕ) : ℕ := common * (n+factor n)^44

def logNumer (n : ℕ) := numerator (n-factor n) (n+factor n)

/-- Endpoints of the rational interval for `log n`, in units of
`1/(10^25 * denominator n)`. The upper endpoint includes the positive
geometric tail and the upper rounding of `log 2`. -/
def loUnits (n : ℕ) : ℕ :=
  n.log2 * 6931471805599453094172321 * denominator n + 2*10^25*logNumer n

def hiUnits (n : ℕ) : ℕ :=
  (n.log2 * 6931471805599453094172322 + 10^5) * denominator n + 2*10^25*logNumer n

/-- Two integer cross products test the claimed logarithmic ceiling. -/
def check (n w : ℕ) : Bool :=
  let d := 10^25 * denominator n
  decide (0 < n ∧ 0 < w ∧ (w-1)*d < 2^40*loUnits n ∧ 2^40*hiUnits n ≤ w*d)

/-- Exact list alignment, including the two end records. -/
def checkRows : List ℕ → List ℕ → Bool
  | [], [] => true
  | n::ns, w::ws => check n w && checkRows ns ws
  | _, _ => false

theorem checkRows_sound {ns ws : List ℕ} (h : checkRows ns ws = true) :
    List.Forall₂ (fun n w => check n w = true) ns ws := by
  induction ns generalizing ws with
  | nil => cases ws <;> simp_all [checkRows]
  | cons a as ih =>
    cases ws with
    | nil => simp [checkRows] at h
    | cons b bs =>
      obtain ⟨ha,hs⟩ := Bool.and_eq_true_iff.mp h
      exact .cons ha (ih hs)

end Sarkozy.RecordInduction.Selected.StagePrice.HistLogs
