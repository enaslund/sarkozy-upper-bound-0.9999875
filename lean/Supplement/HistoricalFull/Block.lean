module

public import Supplement.HistoricalAssembly
public import Supplement.HistoricalFull.Pricing

/-! A portion of the sorted historical forest whose verification can be used at
any preceding key up to its first header. Its numeric fields and its physical
profiles always arise from the same accepted chunks. -/

@[expose] public section

namespace Sarkozy.HistoricalFull

open F3Kernel HistoricalForest HistoricalAssembly
open Supplement.AnchorPrice Supplement.PartitionData

structure Block (c : Cut) where
  first : ℕ
  last : ℕ
  mass : ℕ
  chunks : List CertificateChunk
  prices : Table
  verified : ∀ lo, lo ≤ first → Verified c lo last mass chunks prices

noncomputable def ofReplay (c : Cut) (first last mass : ℕ) (tokens : List ℕ)
    (summary : Summary) (rows : List (List ℕ))
    (head : tokens.head? = some (4*first))
    (accept : chunk (constants c) 0 tokens = some summary)
    (finalKey : summary.last = last) (weight : summary.mass = mass)
    (hw : (factors c).map (fun a => replayWeights (constants c) a tokens) = rows) : Block c where
  first := first
  last := last
  mass := mass
  chunks := [⟨tokens,summary⟩]
  prices := rowTable rows
  verified lo hlo := by
    have htag : Nat.land (4*first) 3 = 0 := by
      change (4*first) &&& (2^2-1) = 0
      rw [Nat.and_two_pow_sub_one_eq_mod]
      omega
    have hshift : Nat.shiftRight (4*first) 2 = first := by
      change (4*first) >>> 2 = first
      rw [Nat.shiftRight_eq_div_pow]; omega
    have h := singleton c head htag (hshift ▸ hlo) accept hw
    rw [finalKey, weight] at h
    exact h

noncomputable def Block.join {c : Cut} (x y : Block c) (order : x.last ≤ y.first) : Block c where
  first := x.first
  last := y.last
  mass := x.mass+y.mass
  chunks := x.chunks++y.chunks
  prices := add x.prices y.prices
  verified lo h := (x.verified lo h).append (y.verified x.last order)

end Sarkozy.HistoricalFull
