module

public import Supplement.IndexMomentNumbers

/-! A block of multiples of four covers the residue class exactly. Trial factors
serve only as hints. The kernel checks each divisor before omitting a price. -/

@[expose] public section

namespace Sarkozy.RecordInduction.IndexMoment

/-- A proper trial divisor proves that a residue-class candidate can be omitted. -/
def blockPrice (p f : ℕ) : ℕ :=
  if 1 < f ∧ f < p ∧ p % f = 0 then 0 else integerPrice p

private theorem blockPrice_ge {p : ℕ} (hp : p.Prime) (f : ℕ) :
    integerPrice p ≤ blockPrice p f := by
  unfold blockPrice
  split
  · rename_i h
    have hf := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h.2.2)
    omega
  · exact le_rfl

/-- Trial factors are packed in base 8192, one digit per candidate, starting
at the upper end of the block. A zero digit charges the full integer price. -/
def blockTotal (start : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | len+1, hints =>
    blockTotal start len (hints / 8192) + blockPrice (4*(start+len)+3) (hints % 8192)

theorem smallSum_block (start len hints : ℕ) :
    IndexCert.smallSum integerPrice (start+len) ≤
      IndexCert.smallSum integerPrice start + blockTotal start len hints := by
  induction len generalizing hints with
  | zero => simp [blockTotal]
  | succ len ih =>
    rw [Nat.add_succ, IndexCert.smallSum, blockTotal, ← Nat.add_assoc]
    apply Nat.add_le_add (ih (hints/8192))
    split
    · rename_i h
      exact blockPrice_ge ((IndexCert.noDiv2_prime_iff (by omega) (by omega)).mp h) _
    · exact Nat.zero_le _

theorem checkedBlock (start len hints cap : ℕ) (h : blockTotal start len hints = cap) :
    IndexCert.smallSum integerPrice (start+len) ≤ IndexCert.smallSum integerPrice start + cap := by
  rw [← h]
  exact smallSum_block start len hints

/-- Compose adjacent price bounds. -/
theorem consecutiveBlocks {a b c u v : ℕ}
    (h : IndexCert.smallSum integerPrice b ≤ IndexCert.smallSum integerPrice a + u)
    (k : IndexCert.smallSum integerPrice c ≤ IndexCert.smallSum integerPrice b + v) :
    IndexCert.smallSum integerPrice c ≤ IndexCert.smallSum integerPrice a + (u+v) := by omega

end Sarkozy.RecordInduction.IndexMoment
