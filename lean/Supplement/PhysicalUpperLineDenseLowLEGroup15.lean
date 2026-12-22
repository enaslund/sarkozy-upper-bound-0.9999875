module

public import Supplement.PhysicalUpperLineDenseLowLEMask

/-! Exhaustive depth-zero cylinders for the physical LE dense mask. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low.Forest.LE
open Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

def g60 : Tree :=
  .fork (7,5) (.fork (13,5) (.fork (9,5) (.fork (15,5) (.fork (1,11) (.fork (13,11) (.fork (3,11) (.fork (15,11) (.fork (1,17) (.fork (7,17) (.fork (3,17) (.fork (9,17) .star (.leaf (8,16) (9,17) 52428 64560 1)) (.leaf (8,16) (3,17) 50790 64560 2)) (.leaf (8,16) (7,17) 28238 64560 3)) (.leaf (8,16) (1,17) 26348 64560 4)) (.leaf (8,16) (15,11) 157260 153264 1)) (.leaf (8,16) (3,11) 50790 153264 2)) (.leaf (8,16) (13,11) 181454 153264 3)) (.leaf (8,16) (1,11) 58604 153264 6)) (.leaf (8,16) (15,5) 157260 154650 2)) (.leaf (8,16) (9,5) 52428 154650 2)) (.leaf (8,16) (13,5) 181958 154650 4)) (.leaf (8,16) (7,5) 60998 154650 6)

theorem check60 : (g60.check half mask {(8,16)} a60)=true := by decide +kernel

def g61 : Tree :=
  .fork (1,11) (.fork (13,11) (.fork (3,11) (.fork (15,11) (.fork (1,17) (.fork (3,17) (.fork (9,17) (.fork (7,17) .star (.fork (13,5) (.fork (9,5) (.fork (15,5) .star (.leaf (7,17) (15,5) 96085 89429 2)) (.leaf (7,17) (9,5) 122197 89429 2)) (.leaf (7,17) (13,5) 120663 89429 4))) (.fork (7,17) (.fork (9,5) (.leaf (7,5) (9,17) 130389 89429 4) (.leaf (7,5) (9,17) 130389 89429 4)) (.fork (9,5) (.leaf (7,5) (9,17) 130389 89429 4) (.leaf (7,5) (9,17) 130389 89429 8)))) (.fork (7,17) (.leaf (7,5) (3,17) 128855 89429 12) (.leaf (7,5) (3,17) 128855 89429 12))) (.fork (7,17) (.leaf (7,5) (1,17) 128861 89429 23) (.leaf (7,5) (1,17) 128861 89429 23))) (.fork (15,5) (.leaf (7,5) (15,11) 96085 218453 4) (.leaf (7,5) (15,11) 96085 218453 4))) (.leaf (7,5) (3,11) 128855 218453 23)) (.fork (13,5) (.leaf (7,5) (13,11) 120671 218453 23) (.leaf (7,5) (13,11) 120671 218453 23))) (.leaf (7,5) (1,11) 128861 218453 64)

theorem check61 : (g61.check half mask {(7,5)} a61)=true := by decide +kernel

def g62 : Tree :=
  .fork (1,11) (.fork (3,11) (.fork (15,11) (.fork (1,17) (.fork (7,17) (.fork (3,17) (.fork (9,17) (.fork (13,11) .star (.fork (9,5) (.fork (15,5) .star (.leaf (13,11) (15,5) 218453 218453 1)) (.leaf (13,11) (9,5) 120277 218453 2))) (.fork (9,5) (.leaf (13,5) (9,17) 120277 89429 3) (.leaf (13,5) (9,17) 120277 89429 3))) (.leaf (13,5) (3,17) 120663 89429 8)) (.leaf (13,5) (7,17) 120671 89429 23)) (.leaf (13,5) (1,17) 120797 89429 32)) (.fork (13,11) (.fork (15,5) (.leaf (13,5) (15,11) 218965 218453 2) (.leaf (13,5) (15,11) 218965 218453 2)) (.fork (15,5) (.leaf (13,5) (15,11) 218965 218453 2) (.leaf (13,5) (15,11) 218965 218453 4)))) (.fork (13,11) (.leaf (13,5) (3,11) 120663 218453 8) (.leaf (13,5) (3,11) 120663 218453 8))) (.fork (13,11) (.leaf (13,5) (1,11) 120797 218453 23) (.leaf (13,5) (1,11) 120797 218453 23))

theorem check62 : (g62.check half mask {(13,5)} a62)=true := by decide +kernel

def g63 : Tree :=
  .fork (1,11) (.fork (13,11) (.fork (3,11) (.fork (15,11) (.fork (1,17) (.fork (7,17) (.fork (3,17) (.fork (9,17) .star (.fork (15,5) .star (.leaf (9,17) (15,5) 87389 89429 1))) (.fork (9,17) (.leaf (9,5) (3,17) 120149 89429 2) (.leaf (9,5) (3,17) 120149 89429 2))) (.fork (9,17) (.leaf (9,5) (7,17) 122205 89429 4) (.leaf (9,5) (7,17) 122205 89429 4))) (.fork (9,17) (.leaf (9,5) (1,17) 120285 89429 6) (.leaf (9,5) (1,17) 120285 89429 6))) (.fork (15,5) (.leaf (9,5) (15,11) 87389 218453 2) (.leaf (9,5) (15,11) 87389 218453 2))) (.leaf (9,5) (3,11) 120149 218453 4)) (.leaf (9,5) (13,11) 120285 218453 8)) (.leaf (9,5) (1,11) 128477 218453 23)

theorem check63 : (g63.check half mask {(9,5)} a63)=true := by decide +kernel

end Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low.Forest.LE
