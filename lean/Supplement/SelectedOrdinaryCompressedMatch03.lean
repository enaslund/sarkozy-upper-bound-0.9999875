module

public import Supplement.SelectedOrdinaryCompressedTable

/-! Kernel replay of the disjoint cylinders whose first edge lies in column 3. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Compressed
open Finset
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem fee_Match03_6 : groupSum false (6,3)=expected false (6,3) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Match03_7 : groupSum false (7,3)=expected false (7,3) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Match03_10 : groupSum false (10,3)=expected false (10,3) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Match03_11 : groupSum false (11,3)=expected false (11,3) := by
  rw [Bits.group_eq]
  decide +kernel

theorem check_Match03 : ∀i : I,(i,3)∈physical false → groupSum false (i,3)=expected false (i,3) := by
  intro i
  fin_cases i
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact fun _=>fee_Match03_6
  · exact fun _=>fee_Match03_7
  · decide +kernel
  · decide +kernel
  · exact fun _=>fee_Match03_10
  · exact fun _=>fee_Match03_11

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Compressed
