module

public import Supplement.SelectedOrdinaryCompressedTable

/-! Kernel replay of the disjoint cylinders whose first edge lies in column 0. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Compressed
open Finset
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem fee_Match00_4 : groupSum false (4,0)=expected false (4,0) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Match00_5 : groupSum false (5,0)=expected false (5,0) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Match00_8 : groupSum false (8,0)=expected false (8,0) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Match00_9 : groupSum false (9,0)=expected false (9,0) := by
  rw [Bits.group_eq]
  decide +kernel

theorem check_Match00 : ∀i : I,(i,0)∈physical false → groupSum false (i,0)=expected false (i,0) := by
  intro i
  fin_cases i
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact fun _=>fee_Match00_4
  · exact fun _=>fee_Match00_5
  · decide +kernel
  · decide +kernel
  · exact fun _=>fee_Match00_8
  · exact fun _=>fee_Match00_9
  · decide +kernel
  · decide +kernel

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Compressed
