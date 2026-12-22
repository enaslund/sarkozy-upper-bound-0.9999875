module

public import Supplement.SelectedOrdinaryCompressedTable

/-! Kernel replay of the disjoint cylinders whose first edge lies in column 6. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Compressed
open Finset
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem fee_Match06_2 : groupSum false (2,6)=expected false (2,6) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Match06_3 : groupSum false (3,6)=expected false (3,6) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Match06_10 : groupSum false (10,6)=expected false (10,6) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Match06_11 : groupSum false (11,6)=expected false (11,6) := by
  rw [Bits.group_eq]
  decide +kernel

theorem check_Match06 : ∀i : I,(i,6)∈physical false → groupSum false (i,6)=expected false (i,6) := by
  intro i
  fin_cases i
  · decide +kernel
  · decide +kernel
  · exact fun _=>fee_Match06_2
  · exact fun _=>fee_Match06_3
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact fun _=>fee_Match06_10
  · exact fun _=>fee_Match06_11

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Compressed
