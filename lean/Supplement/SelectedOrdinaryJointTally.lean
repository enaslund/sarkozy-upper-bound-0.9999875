module

public import Supplement.SelectedOrdinaryJointWeights

/-! The two doubled Gram matrices have the asserted absolute row sums on each of the
nine possible joint field supports. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Joint
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem edge_tally_doubled : ∀ q i,i∈rowSet q → (∑j∈rowSet q,|edgeGram i j|)≤9216 := by decide +kernel
theorem arm_tally_doubled : ∀ q i,i∈rowSet q → (∑j∈rowSet q,|armGram i j|)≤11104 := by decide +kernel
end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Joint
