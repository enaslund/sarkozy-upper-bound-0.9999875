module

public import Supplement.SelectedOrdinaryCompressedTable

/-! Kernel replay of the disjoint cylinders whose first edge lies in column 10. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Compressed
open Finset
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem fee_Match10_2 : groupSum false (2,10)=expected false (2,10) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Match10_3 : groupSum false (3,10)=expected false (3,10) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Match10_6 : groupSum false (6,10)=expected false (6,10) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Match10_7 : groupSum false (7,10)=expected false (7,10) := by
  rw [Bits.group_eq]
  decide +kernel

theorem check_Match10 : ∀i : I,(i,10)∈physical false → groupSum false (i,10)=expected false (i,10) := by
  intro i
  fin_cases i
  · decide +kernel
  · decide +kernel
  · exact fun _=>fee_Match10_2
  · exact fun _=>fee_Match10_3
  · decide +kernel
  · decide +kernel
  · exact fun _=>fee_Match10_6
  · exact fun _=>fee_Match10_7
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Compressed
