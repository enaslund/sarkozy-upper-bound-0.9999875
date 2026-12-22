module

public import Supplement.SelectedOrdinaryCompressedTable

/-! Kernel replay of the disjoint cylinders whose first edge lies in column 7. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Compressed
open Finset
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem fee_Match07_2 : groupSum false (2,7)=expected false (2,7) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Match07_3 : groupSum false (3,7)=expected false (3,7) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Match07_10 : groupSum false (10,7)=expected false (10,7) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Match07_11 : groupSum false (11,7)=expected false (11,7) := by
  rw [Bits.group_eq]
  decide +kernel

theorem check_Match07 : ∀i : I,(i,7)∈physical false → groupSum false (i,7)=expected false (i,7) := by
  intro i
  fin_cases i
  · decide +kernel
  · decide +kernel
  · exact fun _=>fee_Match07_2
  · exact fun _=>fee_Match07_3
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact fun _=>fee_Match07_10
  · exact fun _=>fee_Match07_11

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Compressed
