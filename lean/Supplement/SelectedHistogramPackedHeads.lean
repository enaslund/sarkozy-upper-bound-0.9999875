module

public import Supplement.SelectedHistogramPartStream

/-! Fixed-width serialization of the gaps between consecutive greedy block heads. -/

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay.PackedHeads

/-- Low digits occur first in the physical stream. The count retains zero
digits at the high end of the last word. -/
def digits (width : ℕ) : ℕ → ℕ → List ℕ
  | 0,_ => []
  | count+1,word => word % 2^width :: digits width count (word / 2^width)

def encode (width : ℕ) : List ℕ → ℕ
  | [] => 0
  | x::xs => x + 2^width * encode width xs

theorem digits_encode (width : ℕ) (xs : List ℕ) (h : ∀ x ∈ xs, x < 2^width) :
    digits width xs.length (encode width xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have hb : 0 < 2^width := by positivity
    simp only [List.length_cons,encode,digits,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx,
      Nat.add_mul_div_left _ _ hb,Nat.div_eq_of_lt hx,Nat.zero_add]
    rw [ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

def row (first regular head width : ℕ) (words : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  PartStream.headRow first regular head (words.flatMap fun w => digits width w.1 w.2)

end Sarkozy.PaperNumbers.HistogramReplay.PackedHeads
