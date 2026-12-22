module

public import Supplement.AnchorPrice
public import Supplement.PartitionDataProfile

/-! # The six exact historical parity sums of a checked token stream -/

@[expose] public section

namespace Sarkozy.Supplement.PartitionData

open Sarkozy.F3Kernel Sarkozy.Supplement.AnchorPrice

/-- Extract the actual accepted leaf outputs before evaluating any anchor. -/
noncomputable def replayProfiles (G : Consts) (tokens : List ℕ) : List (ℕ × Profile) :=
  (leafOutputs G tokens (startState 0)).map (fun o => (o.k, profile G o))

def paritySum (os : List (ℕ × Profile)) (base : Bool → ℕ → ℕ) (k : ℕ) (odd : Bool) : ℕ :=
  (os.map fun o => if o.1 = k then
    (if odd then oddWeight base o.2 else evenWeight base o.2) else 0).sum

/-- Ordered as even, odd for each of the three witness sizes in the GMP summation. -/
noncomputable def replayWeights (G : Consts) (a : Basis) (tokens : List ℕ) : List ℕ :=
  let os := replayProfiles G tokens
  [paritySum os a.base 2 false, paritySum os a.base 2 true,
   paritySum os a.base 3 false, paritySum os a.base 3 true,
   paritySum os a.base 4 false, paritySum os a.base 4 true]

end Sarkozy.Supplement.PartitionData
