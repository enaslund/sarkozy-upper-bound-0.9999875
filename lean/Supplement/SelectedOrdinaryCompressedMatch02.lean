module

public import Supplement.SelectedOrdinaryCompressedTable

/-! Kernel replay of the disjoint cylinders whose first edge lies in column 2. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Compressed
open Finset
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem fee_Match02_6 : groupSum false (6,2)=expected false (6,2) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Match02_7 : groupSum false (7,2)=expected false (7,2) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Match02_10 : groupSum false (10,2)=expected false (10,2) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Match02_11 : groupSum false (11,2)=expected false (11,2) := by
  rw [Bits.group_eq]
  decide +kernel

theorem check_Match02 : ∀i : I,(i,2)∈physical false → groupSum false (i,2)=expected false (i,2) := by
  intro i
  fin_cases i
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact fun _=>fee_Match02_6
  · exact fun _=>fee_Match02_7
  · decide +kernel
  · decide +kernel
  · exact fun _=>fee_Match02_10
  · exact fun _=>fee_Match02_11

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Compressed
