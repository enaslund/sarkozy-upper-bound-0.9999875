module

public import Supplement.SelectedOrdinaryCompressedTable

/-! Kernel replay of the disjoint cylinders whose first edge lies in column 11. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Compressed
open Finset
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem fee_Match11_2 : groupSum false (2,11)=expected false (2,11) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Match11_3 : groupSum false (3,11)=expected false (3,11) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Match11_6 : groupSum false (6,11)=expected false (6,11) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Match11_7 : groupSum false (7,11)=expected false (7,11) := by
  rw [Bits.group_eq]
  decide +kernel

theorem check_Match11 : ∀i : I,(i,11)∈physical false → groupSum false (i,11)=expected false (i,11) := by
  intro i
  fin_cases i
  · decide +kernel
  · decide +kernel
  · exact fun _=>fee_Match11_2
  · exact fun _=>fee_Match11_3
  · decide +kernel
  · decide +kernel
  · exact fun _=>fee_Match11_6
  · exact fun _=>fee_Match11_7
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Compressed
