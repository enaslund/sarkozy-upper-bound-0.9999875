module

public import Supplement.SelectedRestorationCensusCounts

/-! Exact quartic sign tests. Splitting by the first two indices bounds each
kernel computation by 561 multisets. The table stores just the two negative
counts. Every other entry must pass the positive test. -/
@[expose] public section

namespace Sarkozy.RecordInduction.Selected.Restoration.Census

def negativeRows : Array (ℕ × ℕ) := #[
  (285,381), (240,327), (197,284), (157,247), (131,219), (95,181), (39,103), (22,67), (7,37), (0,9), (0,5), (0,1), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0),
  (0,0), (229,316), (188,278), (149,231), (121,204), (85,162), (34,90), (18,57), (6,31), (0,9), (0,3), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0),
  (0,0), (0,0), (178,261), (134,220), (108,191), (75,156), (29,83), (13,49), (5,27), (0,7), (0,2), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0),
  (0,0), (0,0), (0,0), (119,208), (95,181), (67,145), (25,72), (11,43), (4,23), (0,5), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0),
  (0,0), (0,0), (0,0), (0,0), (99,184), (67,145), (25,76), (11,46), (4,23), (0,5), (0,1), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0),
  (0,0), (0,0), (0,0), (0,0), (0,0), (65,134), (23,67), (11,40), (4,18), (0,4), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0),
  (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (13,39), (4,23), (1,8), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0),
  (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (3,17), (1,6), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0),
  (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,4), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0),
  (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0),
  (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0),
  (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0),
  (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0),
  (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0),
  (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0),
  (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0),
  (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0),
  (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0),
  (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0),
  (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0),
  (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0),
  (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0),
  (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0),
  (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0),
  (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0),
  (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0),
  (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0),
  (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0),
  (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0),
  (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0),
  (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0),
  (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0),
  (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0)
]

def expectedPair (final : Bool) (a b : Fin 33) : ℕ × ℕ × ℕ :=
  let row := negativeRows[33*a.val + b.val]?.getD (0,0)
  let n := if final then row.2 else row.1
  (n,0,(33-b.val)*(34-b.val)/2 - n)

private def PairChecked (a b : Fin 33) : Prop := ∀ final : Bool, pairCounts final a b = expectedPair final a b

set_option maxRecDepth 100000
set_option maxHeartbeats 0

local macro "check_pair " name:ident a:num b:num : command =>
  `(private theorem $name : PairChecked $a $b := by unfold PairChecked; decide +kernel)

check_pair test00_00 0 0
check_pair test00_01 0 1
check_pair test00_02 0 2
check_pair test00_03 0 3
check_pair test00_04 0 4
check_pair test00_05 0 5
check_pair test00_06 0 6
check_pair test00_07 0 7
check_pair test00_08 0 8
check_pair test00_09 0 9
check_pair test00_10 0 10
check_pair test00_11 0 11
check_pair test00_12 0 12
check_pair test00_13 0 13
check_pair test00_14 0 14
check_pair test00_15 0 15
check_pair test00_16 0 16
check_pair test00_17 0 17
check_pair test00_18 0 18
check_pair test00_19 0 19
check_pair test00_20 0 20
check_pair test00_21 0 21
check_pair test00_22 0 22
check_pair test00_23 0 23
check_pair test00_24 0 24
check_pair test00_25 0 25
check_pair test00_26 0 26
check_pair test00_27 0 27
check_pair test00_28 0 28
check_pair test00_29 0 29
check_pair test00_30 0 30
check_pair test00_31 0 31
check_pair test00_32 0 32

private theorem first00 (b : Fin 33) (h : 0 ≤ b) : PairChecked 0 b := by
  fin_cases b
  · exact test00_00
  · exact test00_01
  · exact test00_02
  · exact test00_03
  · exact test00_04
  · exact test00_05
  · exact test00_06
  · exact test00_07
  · exact test00_08
  · exact test00_09
  · exact test00_10
  · exact test00_11
  · exact test00_12
  · exact test00_13
  · exact test00_14
  · exact test00_15
  · exact test00_16
  · exact test00_17
  · exact test00_18
  · exact test00_19
  · exact test00_20
  · exact test00_21
  · exact test00_22
  · exact test00_23
  · exact test00_24
  · exact test00_25
  · exact test00_26
  · exact test00_27
  · exact test00_28
  · exact test00_29
  · exact test00_30
  · exact test00_31
  · exact test00_32

check_pair test01_01 1 1
check_pair test01_02 1 2
check_pair test01_03 1 3
check_pair test01_04 1 4
check_pair test01_05 1 5
check_pair test01_06 1 6
check_pair test01_07 1 7
check_pair test01_08 1 8
check_pair test01_09 1 9
check_pair test01_10 1 10
check_pair test01_11 1 11
check_pair test01_12 1 12
check_pair test01_13 1 13
check_pair test01_14 1 14
check_pair test01_15 1 15
check_pair test01_16 1 16
check_pair test01_17 1 17
check_pair test01_18 1 18
check_pair test01_19 1 19
check_pair test01_20 1 20
check_pair test01_21 1 21
check_pair test01_22 1 22
check_pair test01_23 1 23
check_pair test01_24 1 24
check_pair test01_25 1 25
check_pair test01_26 1 26
check_pair test01_27 1 27
check_pair test01_28 1 28
check_pair test01_29 1 29
check_pair test01_30 1 30
check_pair test01_31 1 31
check_pair test01_32 1 32

private theorem first01 (b : Fin 33) (h : 1 ≤ b) : PairChecked 1 b := by
  fin_cases b
  · exact False.elim ((by decide : ¬ (1 : Fin 33) ≤ 0) h)
  · exact test01_01
  · exact test01_02
  · exact test01_03
  · exact test01_04
  · exact test01_05
  · exact test01_06
  · exact test01_07
  · exact test01_08
  · exact test01_09
  · exact test01_10
  · exact test01_11
  · exact test01_12
  · exact test01_13
  · exact test01_14
  · exact test01_15
  · exact test01_16
  · exact test01_17
  · exact test01_18
  · exact test01_19
  · exact test01_20
  · exact test01_21
  · exact test01_22
  · exact test01_23
  · exact test01_24
  · exact test01_25
  · exact test01_26
  · exact test01_27
  · exact test01_28
  · exact test01_29
  · exact test01_30
  · exact test01_31
  · exact test01_32

check_pair test02_02 2 2
check_pair test02_03 2 3
check_pair test02_04 2 4
check_pair test02_05 2 5
check_pair test02_06 2 6
check_pair test02_07 2 7
check_pair test02_08 2 8
check_pair test02_09 2 9
check_pair test02_10 2 10
check_pair test02_11 2 11
check_pair test02_12 2 12
check_pair test02_13 2 13
check_pair test02_14 2 14
check_pair test02_15 2 15
check_pair test02_16 2 16
check_pair test02_17 2 17
check_pair test02_18 2 18
check_pair test02_19 2 19
check_pair test02_20 2 20
check_pair test02_21 2 21
check_pair test02_22 2 22
check_pair test02_23 2 23
check_pair test02_24 2 24
check_pair test02_25 2 25
check_pair test02_26 2 26
check_pair test02_27 2 27
check_pair test02_28 2 28
check_pair test02_29 2 29
check_pair test02_30 2 30
check_pair test02_31 2 31
check_pair test02_32 2 32

private theorem first02 (b : Fin 33) (h : 2 ≤ b) : PairChecked 2 b := by
  fin_cases b
  · exact False.elim ((by decide : ¬ (2 : Fin 33) ≤ 0) h)
  · exact False.elim ((by decide : ¬ (2 : Fin 33) ≤ 1) h)
  · exact test02_02
  · exact test02_03
  · exact test02_04
  · exact test02_05
  · exact test02_06
  · exact test02_07
  · exact test02_08
  · exact test02_09
  · exact test02_10
  · exact test02_11
  · exact test02_12
  · exact test02_13
  · exact test02_14
  · exact test02_15
  · exact test02_16
  · exact test02_17
  · exact test02_18
  · exact test02_19
  · exact test02_20
  · exact test02_21
  · exact test02_22
  · exact test02_23
  · exact test02_24
  · exact test02_25
  · exact test02_26
  · exact test02_27
  · exact test02_28
  · exact test02_29
  · exact test02_30
  · exact test02_31
  · exact test02_32

check_pair test03_03 3 3
check_pair test03_04 3 4
check_pair test03_05 3 5
check_pair test03_06 3 6
check_pair test03_07 3 7
check_pair test03_08 3 8
check_pair test03_09 3 9
check_pair test03_10 3 10
check_pair test03_11 3 11
check_pair test03_12 3 12
check_pair test03_13 3 13
check_pair test03_14 3 14
check_pair test03_15 3 15
check_pair test03_16 3 16
check_pair test03_17 3 17
check_pair test03_18 3 18
check_pair test03_19 3 19
check_pair test03_20 3 20
check_pair test03_21 3 21
check_pair test03_22 3 22
check_pair test03_23 3 23
check_pair test03_24 3 24
check_pair test03_25 3 25
check_pair test03_26 3 26
check_pair test03_27 3 27
check_pair test03_28 3 28
check_pair test03_29 3 29
check_pair test03_30 3 30
check_pair test03_31 3 31
check_pair test03_32 3 32

private theorem first03 (b : Fin 33) (h : 3 ≤ b) : PairChecked 3 b := by
  fin_cases b
  · exact False.elim ((by decide : ¬ (3 : Fin 33) ≤ 0) h)
  · exact False.elim ((by decide : ¬ (3 : Fin 33) ≤ 1) h)
  · exact False.elim ((by decide : ¬ (3 : Fin 33) ≤ 2) h)
  · exact test03_03
  · exact test03_04
  · exact test03_05
  · exact test03_06
  · exact test03_07
  · exact test03_08
  · exact test03_09
  · exact test03_10
  · exact test03_11
  · exact test03_12
  · exact test03_13
  · exact test03_14
  · exact test03_15
  · exact test03_16
  · exact test03_17
  · exact test03_18
  · exact test03_19
  · exact test03_20
  · exact test03_21
  · exact test03_22
  · exact test03_23
  · exact test03_24
  · exact test03_25
  · exact test03_26
  · exact test03_27
  · exact test03_28
  · exact test03_29
  · exact test03_30
  · exact test03_31
  · exact test03_32

check_pair test04_04 4 4
check_pair test04_05 4 5
check_pair test04_06 4 6
check_pair test04_07 4 7
check_pair test04_08 4 8
check_pair test04_09 4 9
check_pair test04_10 4 10
check_pair test04_11 4 11
check_pair test04_12 4 12
check_pair test04_13 4 13
check_pair test04_14 4 14
check_pair test04_15 4 15
check_pair test04_16 4 16
check_pair test04_17 4 17
check_pair test04_18 4 18
check_pair test04_19 4 19
check_pair test04_20 4 20
check_pair test04_21 4 21
check_pair test04_22 4 22
check_pair test04_23 4 23
check_pair test04_24 4 24
check_pair test04_25 4 25
check_pair test04_26 4 26
check_pair test04_27 4 27
check_pair test04_28 4 28
check_pair test04_29 4 29
check_pair test04_30 4 30
check_pair test04_31 4 31
check_pair test04_32 4 32

private theorem first04 (b : Fin 33) (h : 4 ≤ b) : PairChecked 4 b := by
  fin_cases b
  · exact False.elim ((by decide : ¬ (4 : Fin 33) ≤ 0) h)
  · exact False.elim ((by decide : ¬ (4 : Fin 33) ≤ 1) h)
  · exact False.elim ((by decide : ¬ (4 : Fin 33) ≤ 2) h)
  · exact False.elim ((by decide : ¬ (4 : Fin 33) ≤ 3) h)
  · exact test04_04
  · exact test04_05
  · exact test04_06
  · exact test04_07
  · exact test04_08
  · exact test04_09
  · exact test04_10
  · exact test04_11
  · exact test04_12
  · exact test04_13
  · exact test04_14
  · exact test04_15
  · exact test04_16
  · exact test04_17
  · exact test04_18
  · exact test04_19
  · exact test04_20
  · exact test04_21
  · exact test04_22
  · exact test04_23
  · exact test04_24
  · exact test04_25
  · exact test04_26
  · exact test04_27
  · exact test04_28
  · exact test04_29
  · exact test04_30
  · exact test04_31
  · exact test04_32

check_pair test05_05 5 5
check_pair test05_06 5 6
check_pair test05_07 5 7
check_pair test05_08 5 8
check_pair test05_09 5 9
check_pair test05_10 5 10
check_pair test05_11 5 11
check_pair test05_12 5 12
check_pair test05_13 5 13
check_pair test05_14 5 14
check_pair test05_15 5 15
check_pair test05_16 5 16
check_pair test05_17 5 17
check_pair test05_18 5 18
check_pair test05_19 5 19
check_pair test05_20 5 20
check_pair test05_21 5 21
check_pair test05_22 5 22
check_pair test05_23 5 23
check_pair test05_24 5 24
check_pair test05_25 5 25
check_pair test05_26 5 26
check_pair test05_27 5 27
check_pair test05_28 5 28
check_pair test05_29 5 29
check_pair test05_30 5 30
check_pair test05_31 5 31
check_pair test05_32 5 32

private theorem first05 (b : Fin 33) (h : 5 ≤ b) : PairChecked 5 b := by
  fin_cases b
  · exact False.elim ((by decide : ¬ (5 : Fin 33) ≤ 0) h)
  · exact False.elim ((by decide : ¬ (5 : Fin 33) ≤ 1) h)
  · exact False.elim ((by decide : ¬ (5 : Fin 33) ≤ 2) h)
  · exact False.elim ((by decide : ¬ (5 : Fin 33) ≤ 3) h)
  · exact False.elim ((by decide : ¬ (5 : Fin 33) ≤ 4) h)
  · exact test05_05
  · exact test05_06
  · exact test05_07
  · exact test05_08
  · exact test05_09
  · exact test05_10
  · exact test05_11
  · exact test05_12
  · exact test05_13
  · exact test05_14
  · exact test05_15
  · exact test05_16
  · exact test05_17
  · exact test05_18
  · exact test05_19
  · exact test05_20
  · exact test05_21
  · exact test05_22
  · exact test05_23
  · exact test05_24
  · exact test05_25
  · exact test05_26
  · exact test05_27
  · exact test05_28
  · exact test05_29
  · exact test05_30
  · exact test05_31
  · exact test05_32

check_pair test06_06 6 6
check_pair test06_07 6 7
check_pair test06_08 6 8
check_pair test06_09 6 9
check_pair test06_10 6 10
check_pair test06_11 6 11
check_pair test06_12 6 12
check_pair test06_13 6 13
check_pair test06_14 6 14
check_pair test06_15 6 15
check_pair test06_16 6 16
check_pair test06_17 6 17
check_pair test06_18 6 18
check_pair test06_19 6 19
check_pair test06_20 6 20
check_pair test06_21 6 21
check_pair test06_22 6 22
check_pair test06_23 6 23
check_pair test06_24 6 24
check_pair test06_25 6 25
check_pair test06_26 6 26
check_pair test06_27 6 27
check_pair test06_28 6 28
check_pair test06_29 6 29
check_pair test06_30 6 30
check_pair test06_31 6 31
check_pair test06_32 6 32

private theorem first06 (b : Fin 33) (h : 6 ≤ b) : PairChecked 6 b := by
  fin_cases b
  · exact False.elim ((by decide : ¬ (6 : Fin 33) ≤ 0) h)
  · exact False.elim ((by decide : ¬ (6 : Fin 33) ≤ 1) h)
  · exact False.elim ((by decide : ¬ (6 : Fin 33) ≤ 2) h)
  · exact False.elim ((by decide : ¬ (6 : Fin 33) ≤ 3) h)
  · exact False.elim ((by decide : ¬ (6 : Fin 33) ≤ 4) h)
  · exact False.elim ((by decide : ¬ (6 : Fin 33) ≤ 5) h)
  · exact test06_06
  · exact test06_07
  · exact test06_08
  · exact test06_09
  · exact test06_10
  · exact test06_11
  · exact test06_12
  · exact test06_13
  · exact test06_14
  · exact test06_15
  · exact test06_16
  · exact test06_17
  · exact test06_18
  · exact test06_19
  · exact test06_20
  · exact test06_21
  · exact test06_22
  · exact test06_23
  · exact test06_24
  · exact test06_25
  · exact test06_26
  · exact test06_27
  · exact test06_28
  · exact test06_29
  · exact test06_30
  · exact test06_31
  · exact test06_32

check_pair test07_07 7 7
check_pair test07_08 7 8
check_pair test07_09 7 9
check_pair test07_10 7 10
check_pair test07_11 7 11
check_pair test07_12 7 12
check_pair test07_13 7 13
check_pair test07_14 7 14
check_pair test07_15 7 15
check_pair test07_16 7 16
check_pair test07_17 7 17
check_pair test07_18 7 18
check_pair test07_19 7 19
check_pair test07_20 7 20
check_pair test07_21 7 21
check_pair test07_22 7 22
check_pair test07_23 7 23
check_pair test07_24 7 24
check_pair test07_25 7 25
check_pair test07_26 7 26
check_pair test07_27 7 27
check_pair test07_28 7 28
check_pair test07_29 7 29
check_pair test07_30 7 30
check_pair test07_31 7 31
check_pair test07_32 7 32

private theorem first07 (b : Fin 33) (h : 7 ≤ b) : PairChecked 7 b := by
  fin_cases b
  · exact False.elim ((by decide : ¬ (7 : Fin 33) ≤ 0) h)
  · exact False.elim ((by decide : ¬ (7 : Fin 33) ≤ 1) h)
  · exact False.elim ((by decide : ¬ (7 : Fin 33) ≤ 2) h)
  · exact False.elim ((by decide : ¬ (7 : Fin 33) ≤ 3) h)
  · exact False.elim ((by decide : ¬ (7 : Fin 33) ≤ 4) h)
  · exact False.elim ((by decide : ¬ (7 : Fin 33) ≤ 5) h)
  · exact False.elim ((by decide : ¬ (7 : Fin 33) ≤ 6) h)
  · exact test07_07
  · exact test07_08
  · exact test07_09
  · exact test07_10
  · exact test07_11
  · exact test07_12
  · exact test07_13
  · exact test07_14
  · exact test07_15
  · exact test07_16
  · exact test07_17
  · exact test07_18
  · exact test07_19
  · exact test07_20
  · exact test07_21
  · exact test07_22
  · exact test07_23
  · exact test07_24
  · exact test07_25
  · exact test07_26
  · exact test07_27
  · exact test07_28
  · exact test07_29
  · exact test07_30
  · exact test07_31
  · exact test07_32

check_pair test08_08 8 8
check_pair test08_09 8 9
check_pair test08_10 8 10
check_pair test08_11 8 11
check_pair test08_12 8 12
check_pair test08_13 8 13
check_pair test08_14 8 14
check_pair test08_15 8 15
check_pair test08_16 8 16
check_pair test08_17 8 17
check_pair test08_18 8 18
check_pair test08_19 8 19
check_pair test08_20 8 20
check_pair test08_21 8 21
check_pair test08_22 8 22
check_pair test08_23 8 23
check_pair test08_24 8 24
check_pair test08_25 8 25
check_pair test08_26 8 26
check_pair test08_27 8 27
check_pair test08_28 8 28
check_pair test08_29 8 29
check_pair test08_30 8 30
check_pair test08_31 8 31
check_pair test08_32 8 32

private theorem first08 (b : Fin 33) (h : 8 ≤ b) : PairChecked 8 b := by
  fin_cases b
  · exact False.elim ((by decide : ¬ (8 : Fin 33) ≤ 0) h)
  · exact False.elim ((by decide : ¬ (8 : Fin 33) ≤ 1) h)
  · exact False.elim ((by decide : ¬ (8 : Fin 33) ≤ 2) h)
  · exact False.elim ((by decide : ¬ (8 : Fin 33) ≤ 3) h)
  · exact False.elim ((by decide : ¬ (8 : Fin 33) ≤ 4) h)
  · exact False.elim ((by decide : ¬ (8 : Fin 33) ≤ 5) h)
  · exact False.elim ((by decide : ¬ (8 : Fin 33) ≤ 6) h)
  · exact False.elim ((by decide : ¬ (8 : Fin 33) ≤ 7) h)
  · exact test08_08
  · exact test08_09
  · exact test08_10
  · exact test08_11
  · exact test08_12
  · exact test08_13
  · exact test08_14
  · exact test08_15
  · exact test08_16
  · exact test08_17
  · exact test08_18
  · exact test08_19
  · exact test08_20
  · exact test08_21
  · exact test08_22
  · exact test08_23
  · exact test08_24
  · exact test08_25
  · exact test08_26
  · exact test08_27
  · exact test08_28
  · exact test08_29
  · exact test08_30
  · exact test08_31
  · exact test08_32

check_pair test09_09 9 9
check_pair test09_10 9 10
check_pair test09_11 9 11
check_pair test09_12 9 12
check_pair test09_13 9 13
check_pair test09_14 9 14
check_pair test09_15 9 15
check_pair test09_16 9 16
check_pair test09_17 9 17
check_pair test09_18 9 18
check_pair test09_19 9 19
check_pair test09_20 9 20
check_pair test09_21 9 21
check_pair test09_22 9 22
check_pair test09_23 9 23
check_pair test09_24 9 24
check_pair test09_25 9 25
check_pair test09_26 9 26
check_pair test09_27 9 27
check_pair test09_28 9 28
check_pair test09_29 9 29
check_pair test09_30 9 30
check_pair test09_31 9 31
check_pair test09_32 9 32

private theorem first09 (b : Fin 33) (h : 9 ≤ b) : PairChecked 9 b := by
  fin_cases b
  · exact False.elim ((by decide : ¬ (9 : Fin 33) ≤ 0) h)
  · exact False.elim ((by decide : ¬ (9 : Fin 33) ≤ 1) h)
  · exact False.elim ((by decide : ¬ (9 : Fin 33) ≤ 2) h)
  · exact False.elim ((by decide : ¬ (9 : Fin 33) ≤ 3) h)
  · exact False.elim ((by decide : ¬ (9 : Fin 33) ≤ 4) h)
  · exact False.elim ((by decide : ¬ (9 : Fin 33) ≤ 5) h)
  · exact False.elim ((by decide : ¬ (9 : Fin 33) ≤ 6) h)
  · exact False.elim ((by decide : ¬ (9 : Fin 33) ≤ 7) h)
  · exact False.elim ((by decide : ¬ (9 : Fin 33) ≤ 8) h)
  · exact test09_09
  · exact test09_10
  · exact test09_11
  · exact test09_12
  · exact test09_13
  · exact test09_14
  · exact test09_15
  · exact test09_16
  · exact test09_17
  · exact test09_18
  · exact test09_19
  · exact test09_20
  · exact test09_21
  · exact test09_22
  · exact test09_23
  · exact test09_24
  · exact test09_25
  · exact test09_26
  · exact test09_27
  · exact test09_28
  · exact test09_29
  · exact test09_30
  · exact test09_31
  · exact test09_32

check_pair test10_10 10 10
check_pair test10_11 10 11
check_pair test10_12 10 12
check_pair test10_13 10 13
check_pair test10_14 10 14
check_pair test10_15 10 15
check_pair test10_16 10 16
check_pair test10_17 10 17
check_pair test10_18 10 18
check_pair test10_19 10 19
check_pair test10_20 10 20
check_pair test10_21 10 21
check_pair test10_22 10 22
check_pair test10_23 10 23
check_pair test10_24 10 24
check_pair test10_25 10 25
check_pair test10_26 10 26
check_pair test10_27 10 27
check_pair test10_28 10 28
check_pair test10_29 10 29
check_pair test10_30 10 30
check_pair test10_31 10 31
check_pair test10_32 10 32

private theorem first10 (b : Fin 33) (h : 10 ≤ b) : PairChecked 10 b := by
  fin_cases b
  · exact False.elim ((by decide : ¬ (10 : Fin 33) ≤ 0) h)
  · exact False.elim ((by decide : ¬ (10 : Fin 33) ≤ 1) h)
  · exact False.elim ((by decide : ¬ (10 : Fin 33) ≤ 2) h)
  · exact False.elim ((by decide : ¬ (10 : Fin 33) ≤ 3) h)
  · exact False.elim ((by decide : ¬ (10 : Fin 33) ≤ 4) h)
  · exact False.elim ((by decide : ¬ (10 : Fin 33) ≤ 5) h)
  · exact False.elim ((by decide : ¬ (10 : Fin 33) ≤ 6) h)
  · exact False.elim ((by decide : ¬ (10 : Fin 33) ≤ 7) h)
  · exact False.elim ((by decide : ¬ (10 : Fin 33) ≤ 8) h)
  · exact False.elim ((by decide : ¬ (10 : Fin 33) ≤ 9) h)
  · exact test10_10
  · exact test10_11
  · exact test10_12
  · exact test10_13
  · exact test10_14
  · exact test10_15
  · exact test10_16
  · exact test10_17
  · exact test10_18
  · exact test10_19
  · exact test10_20
  · exact test10_21
  · exact test10_22
  · exact test10_23
  · exact test10_24
  · exact test10_25
  · exact test10_26
  · exact test10_27
  · exact test10_28
  · exact test10_29
  · exact test10_30
  · exact test10_31
  · exact test10_32

check_pair test11_11 11 11
check_pair test11_12 11 12
check_pair test11_13 11 13
check_pair test11_14 11 14
check_pair test11_15 11 15
check_pair test11_16 11 16
check_pair test11_17 11 17
check_pair test11_18 11 18
check_pair test11_19 11 19
check_pair test11_20 11 20
check_pair test11_21 11 21
check_pair test11_22 11 22
check_pair test11_23 11 23
check_pair test11_24 11 24
check_pair test11_25 11 25
check_pair test11_26 11 26
check_pair test11_27 11 27
check_pair test11_28 11 28
check_pair test11_29 11 29
check_pair test11_30 11 30
check_pair test11_31 11 31
check_pair test11_32 11 32

private theorem first11 (b : Fin 33) (h : 11 ≤ b) : PairChecked 11 b := by
  fin_cases b
  · exact False.elim ((by decide : ¬ (11 : Fin 33) ≤ 0) h)
  · exact False.elim ((by decide : ¬ (11 : Fin 33) ≤ 1) h)
  · exact False.elim ((by decide : ¬ (11 : Fin 33) ≤ 2) h)
  · exact False.elim ((by decide : ¬ (11 : Fin 33) ≤ 3) h)
  · exact False.elim ((by decide : ¬ (11 : Fin 33) ≤ 4) h)
  · exact False.elim ((by decide : ¬ (11 : Fin 33) ≤ 5) h)
  · exact False.elim ((by decide : ¬ (11 : Fin 33) ≤ 6) h)
  · exact False.elim ((by decide : ¬ (11 : Fin 33) ≤ 7) h)
  · exact False.elim ((by decide : ¬ (11 : Fin 33) ≤ 8) h)
  · exact False.elim ((by decide : ¬ (11 : Fin 33) ≤ 9) h)
  · exact False.elim ((by decide : ¬ (11 : Fin 33) ≤ 10) h)
  · exact test11_11
  · exact test11_12
  · exact test11_13
  · exact test11_14
  · exact test11_15
  · exact test11_16
  · exact test11_17
  · exact test11_18
  · exact test11_19
  · exact test11_20
  · exact test11_21
  · exact test11_22
  · exact test11_23
  · exact test11_24
  · exact test11_25
  · exact test11_26
  · exact test11_27
  · exact test11_28
  · exact test11_29
  · exact test11_30
  · exact test11_31
  · exact test11_32

check_pair test12_12 12 12
check_pair test12_13 12 13
check_pair test12_14 12 14
check_pair test12_15 12 15
check_pair test12_16 12 16
check_pair test12_17 12 17
check_pair test12_18 12 18
check_pair test12_19 12 19
check_pair test12_20 12 20
check_pair test12_21 12 21
check_pair test12_22 12 22
check_pair test12_23 12 23
check_pair test12_24 12 24
check_pair test12_25 12 25
check_pair test12_26 12 26
check_pair test12_27 12 27
check_pair test12_28 12 28
check_pair test12_29 12 29
check_pair test12_30 12 30
check_pair test12_31 12 31
check_pair test12_32 12 32

private theorem first12 (b : Fin 33) (h : 12 ≤ b) : PairChecked 12 b := by
  fin_cases b
  · exact False.elim ((by decide : ¬ (12 : Fin 33) ≤ 0) h)
  · exact False.elim ((by decide : ¬ (12 : Fin 33) ≤ 1) h)
  · exact False.elim ((by decide : ¬ (12 : Fin 33) ≤ 2) h)
  · exact False.elim ((by decide : ¬ (12 : Fin 33) ≤ 3) h)
  · exact False.elim ((by decide : ¬ (12 : Fin 33) ≤ 4) h)
  · exact False.elim ((by decide : ¬ (12 : Fin 33) ≤ 5) h)
  · exact False.elim ((by decide : ¬ (12 : Fin 33) ≤ 6) h)
  · exact False.elim ((by decide : ¬ (12 : Fin 33) ≤ 7) h)
  · exact False.elim ((by decide : ¬ (12 : Fin 33) ≤ 8) h)
  · exact False.elim ((by decide : ¬ (12 : Fin 33) ≤ 9) h)
  · exact False.elim ((by decide : ¬ (12 : Fin 33) ≤ 10) h)
  · exact False.elim ((by decide : ¬ (12 : Fin 33) ≤ 11) h)
  · exact test12_12
  · exact test12_13
  · exact test12_14
  · exact test12_15
  · exact test12_16
  · exact test12_17
  · exact test12_18
  · exact test12_19
  · exact test12_20
  · exact test12_21
  · exact test12_22
  · exact test12_23
  · exact test12_24
  · exact test12_25
  · exact test12_26
  · exact test12_27
  · exact test12_28
  · exact test12_29
  · exact test12_30
  · exact test12_31
  · exact test12_32

check_pair test13_13 13 13
check_pair test13_14 13 14
check_pair test13_15 13 15
check_pair test13_16 13 16
check_pair test13_17 13 17
check_pair test13_18 13 18
check_pair test13_19 13 19
check_pair test13_20 13 20
check_pair test13_21 13 21
check_pair test13_22 13 22
check_pair test13_23 13 23
check_pair test13_24 13 24
check_pair test13_25 13 25
check_pair test13_26 13 26
check_pair test13_27 13 27
check_pair test13_28 13 28
check_pair test13_29 13 29
check_pair test13_30 13 30
check_pair test13_31 13 31
check_pair test13_32 13 32

private theorem first13 (b : Fin 33) (h : 13 ≤ b) : PairChecked 13 b := by
  fin_cases b
  · exact False.elim ((by decide : ¬ (13 : Fin 33) ≤ 0) h)
  · exact False.elim ((by decide : ¬ (13 : Fin 33) ≤ 1) h)
  · exact False.elim ((by decide : ¬ (13 : Fin 33) ≤ 2) h)
  · exact False.elim ((by decide : ¬ (13 : Fin 33) ≤ 3) h)
  · exact False.elim ((by decide : ¬ (13 : Fin 33) ≤ 4) h)
  · exact False.elim ((by decide : ¬ (13 : Fin 33) ≤ 5) h)
  · exact False.elim ((by decide : ¬ (13 : Fin 33) ≤ 6) h)
  · exact False.elim ((by decide : ¬ (13 : Fin 33) ≤ 7) h)
  · exact False.elim ((by decide : ¬ (13 : Fin 33) ≤ 8) h)
  · exact False.elim ((by decide : ¬ (13 : Fin 33) ≤ 9) h)
  · exact False.elim ((by decide : ¬ (13 : Fin 33) ≤ 10) h)
  · exact False.elim ((by decide : ¬ (13 : Fin 33) ≤ 11) h)
  · exact False.elim ((by decide : ¬ (13 : Fin 33) ≤ 12) h)
  · exact test13_13
  · exact test13_14
  · exact test13_15
  · exact test13_16
  · exact test13_17
  · exact test13_18
  · exact test13_19
  · exact test13_20
  · exact test13_21
  · exact test13_22
  · exact test13_23
  · exact test13_24
  · exact test13_25
  · exact test13_26
  · exact test13_27
  · exact test13_28
  · exact test13_29
  · exact test13_30
  · exact test13_31
  · exact test13_32

check_pair test14_14 14 14
check_pair test14_15 14 15
check_pair test14_16 14 16
check_pair test14_17 14 17
check_pair test14_18 14 18
check_pair test14_19 14 19
check_pair test14_20 14 20
check_pair test14_21 14 21
check_pair test14_22 14 22
check_pair test14_23 14 23
check_pair test14_24 14 24
check_pair test14_25 14 25
check_pair test14_26 14 26
check_pair test14_27 14 27
check_pair test14_28 14 28
check_pair test14_29 14 29
check_pair test14_30 14 30
check_pair test14_31 14 31
check_pair test14_32 14 32

private theorem first14 (b : Fin 33) (h : 14 ≤ b) : PairChecked 14 b := by
  fin_cases b
  · exact False.elim ((by decide : ¬ (14 : Fin 33) ≤ 0) h)
  · exact False.elim ((by decide : ¬ (14 : Fin 33) ≤ 1) h)
  · exact False.elim ((by decide : ¬ (14 : Fin 33) ≤ 2) h)
  · exact False.elim ((by decide : ¬ (14 : Fin 33) ≤ 3) h)
  · exact False.elim ((by decide : ¬ (14 : Fin 33) ≤ 4) h)
  · exact False.elim ((by decide : ¬ (14 : Fin 33) ≤ 5) h)
  · exact False.elim ((by decide : ¬ (14 : Fin 33) ≤ 6) h)
  · exact False.elim ((by decide : ¬ (14 : Fin 33) ≤ 7) h)
  · exact False.elim ((by decide : ¬ (14 : Fin 33) ≤ 8) h)
  · exact False.elim ((by decide : ¬ (14 : Fin 33) ≤ 9) h)
  · exact False.elim ((by decide : ¬ (14 : Fin 33) ≤ 10) h)
  · exact False.elim ((by decide : ¬ (14 : Fin 33) ≤ 11) h)
  · exact False.elim ((by decide : ¬ (14 : Fin 33) ≤ 12) h)
  · exact False.elim ((by decide : ¬ (14 : Fin 33) ≤ 13) h)
  · exact test14_14
  · exact test14_15
  · exact test14_16
  · exact test14_17
  · exact test14_18
  · exact test14_19
  · exact test14_20
  · exact test14_21
  · exact test14_22
  · exact test14_23
  · exact test14_24
  · exact test14_25
  · exact test14_26
  · exact test14_27
  · exact test14_28
  · exact test14_29
  · exact test14_30
  · exact test14_31
  · exact test14_32

check_pair test15_15 15 15
check_pair test15_16 15 16
check_pair test15_17 15 17
check_pair test15_18 15 18
check_pair test15_19 15 19
check_pair test15_20 15 20
check_pair test15_21 15 21
check_pair test15_22 15 22
check_pair test15_23 15 23
check_pair test15_24 15 24
check_pair test15_25 15 25
check_pair test15_26 15 26
check_pair test15_27 15 27
check_pair test15_28 15 28
check_pair test15_29 15 29
check_pair test15_30 15 30
check_pair test15_31 15 31
check_pair test15_32 15 32

private theorem first15 (b : Fin 33) (h : 15 ≤ b) : PairChecked 15 b := by
  fin_cases b
  · exact False.elim ((by decide : ¬ (15 : Fin 33) ≤ 0) h)
  · exact False.elim ((by decide : ¬ (15 : Fin 33) ≤ 1) h)
  · exact False.elim ((by decide : ¬ (15 : Fin 33) ≤ 2) h)
  · exact False.elim ((by decide : ¬ (15 : Fin 33) ≤ 3) h)
  · exact False.elim ((by decide : ¬ (15 : Fin 33) ≤ 4) h)
  · exact False.elim ((by decide : ¬ (15 : Fin 33) ≤ 5) h)
  · exact False.elim ((by decide : ¬ (15 : Fin 33) ≤ 6) h)
  · exact False.elim ((by decide : ¬ (15 : Fin 33) ≤ 7) h)
  · exact False.elim ((by decide : ¬ (15 : Fin 33) ≤ 8) h)
  · exact False.elim ((by decide : ¬ (15 : Fin 33) ≤ 9) h)
  · exact False.elim ((by decide : ¬ (15 : Fin 33) ≤ 10) h)
  · exact False.elim ((by decide : ¬ (15 : Fin 33) ≤ 11) h)
  · exact False.elim ((by decide : ¬ (15 : Fin 33) ≤ 12) h)
  · exact False.elim ((by decide : ¬ (15 : Fin 33) ≤ 13) h)
  · exact False.elim ((by decide : ¬ (15 : Fin 33) ≤ 14) h)
  · exact test15_15
  · exact test15_16
  · exact test15_17
  · exact test15_18
  · exact test15_19
  · exact test15_20
  · exact test15_21
  · exact test15_22
  · exact test15_23
  · exact test15_24
  · exact test15_25
  · exact test15_26
  · exact test15_27
  · exact test15_28
  · exact test15_29
  · exact test15_30
  · exact test15_31
  · exact test15_32

check_pair test16_16 16 16
check_pair test16_17 16 17
check_pair test16_18 16 18
check_pair test16_19 16 19
check_pair test16_20 16 20
check_pair test16_21 16 21
check_pair test16_22 16 22
check_pair test16_23 16 23
check_pair test16_24 16 24
check_pair test16_25 16 25
check_pair test16_26 16 26
check_pair test16_27 16 27
check_pair test16_28 16 28
check_pair test16_29 16 29
check_pair test16_30 16 30
check_pair test16_31 16 31
check_pair test16_32 16 32

private theorem first16 (b : Fin 33) (h : 16 ≤ b) : PairChecked 16 b := by
  fin_cases b
  · exact False.elim ((by decide : ¬ (16 : Fin 33) ≤ 0) h)
  · exact False.elim ((by decide : ¬ (16 : Fin 33) ≤ 1) h)
  · exact False.elim ((by decide : ¬ (16 : Fin 33) ≤ 2) h)
  · exact False.elim ((by decide : ¬ (16 : Fin 33) ≤ 3) h)
  · exact False.elim ((by decide : ¬ (16 : Fin 33) ≤ 4) h)
  · exact False.elim ((by decide : ¬ (16 : Fin 33) ≤ 5) h)
  · exact False.elim ((by decide : ¬ (16 : Fin 33) ≤ 6) h)
  · exact False.elim ((by decide : ¬ (16 : Fin 33) ≤ 7) h)
  · exact False.elim ((by decide : ¬ (16 : Fin 33) ≤ 8) h)
  · exact False.elim ((by decide : ¬ (16 : Fin 33) ≤ 9) h)
  · exact False.elim ((by decide : ¬ (16 : Fin 33) ≤ 10) h)
  · exact False.elim ((by decide : ¬ (16 : Fin 33) ≤ 11) h)
  · exact False.elim ((by decide : ¬ (16 : Fin 33) ≤ 12) h)
  · exact False.elim ((by decide : ¬ (16 : Fin 33) ≤ 13) h)
  · exact False.elim ((by decide : ¬ (16 : Fin 33) ≤ 14) h)
  · exact False.elim ((by decide : ¬ (16 : Fin 33) ≤ 15) h)
  · exact test16_16
  · exact test16_17
  · exact test16_18
  · exact test16_19
  · exact test16_20
  · exact test16_21
  · exact test16_22
  · exact test16_23
  · exact test16_24
  · exact test16_25
  · exact test16_26
  · exact test16_27
  · exact test16_28
  · exact test16_29
  · exact test16_30
  · exact test16_31
  · exact test16_32

check_pair test17_17 17 17
check_pair test17_18 17 18
check_pair test17_19 17 19
check_pair test17_20 17 20
check_pair test17_21 17 21
check_pair test17_22 17 22
check_pair test17_23 17 23
check_pair test17_24 17 24
check_pair test17_25 17 25
check_pair test17_26 17 26
check_pair test17_27 17 27
check_pair test17_28 17 28
check_pair test17_29 17 29
check_pair test17_30 17 30
check_pair test17_31 17 31
check_pair test17_32 17 32

private theorem first17 (b : Fin 33) (h : 17 ≤ b) : PairChecked 17 b := by
  fin_cases b
  · exact False.elim ((by decide : ¬ (17 : Fin 33) ≤ 0) h)
  · exact False.elim ((by decide : ¬ (17 : Fin 33) ≤ 1) h)
  · exact False.elim ((by decide : ¬ (17 : Fin 33) ≤ 2) h)
  · exact False.elim ((by decide : ¬ (17 : Fin 33) ≤ 3) h)
  · exact False.elim ((by decide : ¬ (17 : Fin 33) ≤ 4) h)
  · exact False.elim ((by decide : ¬ (17 : Fin 33) ≤ 5) h)
  · exact False.elim ((by decide : ¬ (17 : Fin 33) ≤ 6) h)
  · exact False.elim ((by decide : ¬ (17 : Fin 33) ≤ 7) h)
  · exact False.elim ((by decide : ¬ (17 : Fin 33) ≤ 8) h)
  · exact False.elim ((by decide : ¬ (17 : Fin 33) ≤ 9) h)
  · exact False.elim ((by decide : ¬ (17 : Fin 33) ≤ 10) h)
  · exact False.elim ((by decide : ¬ (17 : Fin 33) ≤ 11) h)
  · exact False.elim ((by decide : ¬ (17 : Fin 33) ≤ 12) h)
  · exact False.elim ((by decide : ¬ (17 : Fin 33) ≤ 13) h)
  · exact False.elim ((by decide : ¬ (17 : Fin 33) ≤ 14) h)
  · exact False.elim ((by decide : ¬ (17 : Fin 33) ≤ 15) h)
  · exact False.elim ((by decide : ¬ (17 : Fin 33) ≤ 16) h)
  · exact test17_17
  · exact test17_18
  · exact test17_19
  · exact test17_20
  · exact test17_21
  · exact test17_22
  · exact test17_23
  · exact test17_24
  · exact test17_25
  · exact test17_26
  · exact test17_27
  · exact test17_28
  · exact test17_29
  · exact test17_30
  · exact test17_31
  · exact test17_32

check_pair test18_18 18 18
check_pair test18_19 18 19
check_pair test18_20 18 20
check_pair test18_21 18 21
check_pair test18_22 18 22
check_pair test18_23 18 23
check_pair test18_24 18 24
check_pair test18_25 18 25
check_pair test18_26 18 26
check_pair test18_27 18 27
check_pair test18_28 18 28
check_pair test18_29 18 29
check_pair test18_30 18 30
check_pair test18_31 18 31
check_pair test18_32 18 32

private theorem first18 (b : Fin 33) (h : 18 ≤ b) : PairChecked 18 b := by
  fin_cases b
  · exact False.elim ((by decide : ¬ (18 : Fin 33) ≤ 0) h)
  · exact False.elim ((by decide : ¬ (18 : Fin 33) ≤ 1) h)
  · exact False.elim ((by decide : ¬ (18 : Fin 33) ≤ 2) h)
  · exact False.elim ((by decide : ¬ (18 : Fin 33) ≤ 3) h)
  · exact False.elim ((by decide : ¬ (18 : Fin 33) ≤ 4) h)
  · exact False.elim ((by decide : ¬ (18 : Fin 33) ≤ 5) h)
  · exact False.elim ((by decide : ¬ (18 : Fin 33) ≤ 6) h)
  · exact False.elim ((by decide : ¬ (18 : Fin 33) ≤ 7) h)
  · exact False.elim ((by decide : ¬ (18 : Fin 33) ≤ 8) h)
  · exact False.elim ((by decide : ¬ (18 : Fin 33) ≤ 9) h)
  · exact False.elim ((by decide : ¬ (18 : Fin 33) ≤ 10) h)
  · exact False.elim ((by decide : ¬ (18 : Fin 33) ≤ 11) h)
  · exact False.elim ((by decide : ¬ (18 : Fin 33) ≤ 12) h)
  · exact False.elim ((by decide : ¬ (18 : Fin 33) ≤ 13) h)
  · exact False.elim ((by decide : ¬ (18 : Fin 33) ≤ 14) h)
  · exact False.elim ((by decide : ¬ (18 : Fin 33) ≤ 15) h)
  · exact False.elim ((by decide : ¬ (18 : Fin 33) ≤ 16) h)
  · exact False.elim ((by decide : ¬ (18 : Fin 33) ≤ 17) h)
  · exact test18_18
  · exact test18_19
  · exact test18_20
  · exact test18_21
  · exact test18_22
  · exact test18_23
  · exact test18_24
  · exact test18_25
  · exact test18_26
  · exact test18_27
  · exact test18_28
  · exact test18_29
  · exact test18_30
  · exact test18_31
  · exact test18_32

check_pair test19_19 19 19
check_pair test19_20 19 20
check_pair test19_21 19 21
check_pair test19_22 19 22
check_pair test19_23 19 23
check_pair test19_24 19 24
check_pair test19_25 19 25
check_pair test19_26 19 26
check_pair test19_27 19 27
check_pair test19_28 19 28
check_pair test19_29 19 29
check_pair test19_30 19 30
check_pair test19_31 19 31
check_pair test19_32 19 32

private theorem first19 (b : Fin 33) (h : 19 ≤ b) : PairChecked 19 b := by
  fin_cases b
  · exact False.elim ((by decide : ¬ (19 : Fin 33) ≤ 0) h)
  · exact False.elim ((by decide : ¬ (19 : Fin 33) ≤ 1) h)
  · exact False.elim ((by decide : ¬ (19 : Fin 33) ≤ 2) h)
  · exact False.elim ((by decide : ¬ (19 : Fin 33) ≤ 3) h)
  · exact False.elim ((by decide : ¬ (19 : Fin 33) ≤ 4) h)
  · exact False.elim ((by decide : ¬ (19 : Fin 33) ≤ 5) h)
  · exact False.elim ((by decide : ¬ (19 : Fin 33) ≤ 6) h)
  · exact False.elim ((by decide : ¬ (19 : Fin 33) ≤ 7) h)
  · exact False.elim ((by decide : ¬ (19 : Fin 33) ≤ 8) h)
  · exact False.elim ((by decide : ¬ (19 : Fin 33) ≤ 9) h)
  · exact False.elim ((by decide : ¬ (19 : Fin 33) ≤ 10) h)
  · exact False.elim ((by decide : ¬ (19 : Fin 33) ≤ 11) h)
  · exact False.elim ((by decide : ¬ (19 : Fin 33) ≤ 12) h)
  · exact False.elim ((by decide : ¬ (19 : Fin 33) ≤ 13) h)
  · exact False.elim ((by decide : ¬ (19 : Fin 33) ≤ 14) h)
  · exact False.elim ((by decide : ¬ (19 : Fin 33) ≤ 15) h)
  · exact False.elim ((by decide : ¬ (19 : Fin 33) ≤ 16) h)
  · exact False.elim ((by decide : ¬ (19 : Fin 33) ≤ 17) h)
  · exact False.elim ((by decide : ¬ (19 : Fin 33) ≤ 18) h)
  · exact test19_19
  · exact test19_20
  · exact test19_21
  · exact test19_22
  · exact test19_23
  · exact test19_24
  · exact test19_25
  · exact test19_26
  · exact test19_27
  · exact test19_28
  · exact test19_29
  · exact test19_30
  · exact test19_31
  · exact test19_32

check_pair test20_20 20 20
check_pair test20_21 20 21
check_pair test20_22 20 22
check_pair test20_23 20 23
check_pair test20_24 20 24
check_pair test20_25 20 25
check_pair test20_26 20 26
check_pair test20_27 20 27
check_pair test20_28 20 28
check_pair test20_29 20 29
check_pair test20_30 20 30
check_pair test20_31 20 31
check_pair test20_32 20 32

private theorem first20 (b : Fin 33) (h : 20 ≤ b) : PairChecked 20 b := by
  fin_cases b
  · exact False.elim ((by decide : ¬ (20 : Fin 33) ≤ 0) h)
  · exact False.elim ((by decide : ¬ (20 : Fin 33) ≤ 1) h)
  · exact False.elim ((by decide : ¬ (20 : Fin 33) ≤ 2) h)
  · exact False.elim ((by decide : ¬ (20 : Fin 33) ≤ 3) h)
  · exact False.elim ((by decide : ¬ (20 : Fin 33) ≤ 4) h)
  · exact False.elim ((by decide : ¬ (20 : Fin 33) ≤ 5) h)
  · exact False.elim ((by decide : ¬ (20 : Fin 33) ≤ 6) h)
  · exact False.elim ((by decide : ¬ (20 : Fin 33) ≤ 7) h)
  · exact False.elim ((by decide : ¬ (20 : Fin 33) ≤ 8) h)
  · exact False.elim ((by decide : ¬ (20 : Fin 33) ≤ 9) h)
  · exact False.elim ((by decide : ¬ (20 : Fin 33) ≤ 10) h)
  · exact False.elim ((by decide : ¬ (20 : Fin 33) ≤ 11) h)
  · exact False.elim ((by decide : ¬ (20 : Fin 33) ≤ 12) h)
  · exact False.elim ((by decide : ¬ (20 : Fin 33) ≤ 13) h)
  · exact False.elim ((by decide : ¬ (20 : Fin 33) ≤ 14) h)
  · exact False.elim ((by decide : ¬ (20 : Fin 33) ≤ 15) h)
  · exact False.elim ((by decide : ¬ (20 : Fin 33) ≤ 16) h)
  · exact False.elim ((by decide : ¬ (20 : Fin 33) ≤ 17) h)
  · exact False.elim ((by decide : ¬ (20 : Fin 33) ≤ 18) h)
  · exact False.elim ((by decide : ¬ (20 : Fin 33) ≤ 19) h)
  · exact test20_20
  · exact test20_21
  · exact test20_22
  · exact test20_23
  · exact test20_24
  · exact test20_25
  · exact test20_26
  · exact test20_27
  · exact test20_28
  · exact test20_29
  · exact test20_30
  · exact test20_31
  · exact test20_32

check_pair test21_21 21 21
check_pair test21_22 21 22
check_pair test21_23 21 23
check_pair test21_24 21 24
check_pair test21_25 21 25
check_pair test21_26 21 26
check_pair test21_27 21 27
check_pair test21_28 21 28
check_pair test21_29 21 29
check_pair test21_30 21 30
check_pair test21_31 21 31
check_pair test21_32 21 32

private theorem first21 (b : Fin 33) (h : 21 ≤ b) : PairChecked 21 b := by
  fin_cases b
  · exact False.elim ((by decide : ¬ (21 : Fin 33) ≤ 0) h)
  · exact False.elim ((by decide : ¬ (21 : Fin 33) ≤ 1) h)
  · exact False.elim ((by decide : ¬ (21 : Fin 33) ≤ 2) h)
  · exact False.elim ((by decide : ¬ (21 : Fin 33) ≤ 3) h)
  · exact False.elim ((by decide : ¬ (21 : Fin 33) ≤ 4) h)
  · exact False.elim ((by decide : ¬ (21 : Fin 33) ≤ 5) h)
  · exact False.elim ((by decide : ¬ (21 : Fin 33) ≤ 6) h)
  · exact False.elim ((by decide : ¬ (21 : Fin 33) ≤ 7) h)
  · exact False.elim ((by decide : ¬ (21 : Fin 33) ≤ 8) h)
  · exact False.elim ((by decide : ¬ (21 : Fin 33) ≤ 9) h)
  · exact False.elim ((by decide : ¬ (21 : Fin 33) ≤ 10) h)
  · exact False.elim ((by decide : ¬ (21 : Fin 33) ≤ 11) h)
  · exact False.elim ((by decide : ¬ (21 : Fin 33) ≤ 12) h)
  · exact False.elim ((by decide : ¬ (21 : Fin 33) ≤ 13) h)
  · exact False.elim ((by decide : ¬ (21 : Fin 33) ≤ 14) h)
  · exact False.elim ((by decide : ¬ (21 : Fin 33) ≤ 15) h)
  · exact False.elim ((by decide : ¬ (21 : Fin 33) ≤ 16) h)
  · exact False.elim ((by decide : ¬ (21 : Fin 33) ≤ 17) h)
  · exact False.elim ((by decide : ¬ (21 : Fin 33) ≤ 18) h)
  · exact False.elim ((by decide : ¬ (21 : Fin 33) ≤ 19) h)
  · exact False.elim ((by decide : ¬ (21 : Fin 33) ≤ 20) h)
  · exact test21_21
  · exact test21_22
  · exact test21_23
  · exact test21_24
  · exact test21_25
  · exact test21_26
  · exact test21_27
  · exact test21_28
  · exact test21_29
  · exact test21_30
  · exact test21_31
  · exact test21_32

check_pair test22_22 22 22
check_pair test22_23 22 23
check_pair test22_24 22 24
check_pair test22_25 22 25
check_pair test22_26 22 26
check_pair test22_27 22 27
check_pair test22_28 22 28
check_pair test22_29 22 29
check_pair test22_30 22 30
check_pair test22_31 22 31
check_pair test22_32 22 32

private theorem first22 (b : Fin 33) (h : 22 ≤ b) : PairChecked 22 b := by
  fin_cases b
  · exact False.elim ((by decide : ¬ (22 : Fin 33) ≤ 0) h)
  · exact False.elim ((by decide : ¬ (22 : Fin 33) ≤ 1) h)
  · exact False.elim ((by decide : ¬ (22 : Fin 33) ≤ 2) h)
  · exact False.elim ((by decide : ¬ (22 : Fin 33) ≤ 3) h)
  · exact False.elim ((by decide : ¬ (22 : Fin 33) ≤ 4) h)
  · exact False.elim ((by decide : ¬ (22 : Fin 33) ≤ 5) h)
  · exact False.elim ((by decide : ¬ (22 : Fin 33) ≤ 6) h)
  · exact False.elim ((by decide : ¬ (22 : Fin 33) ≤ 7) h)
  · exact False.elim ((by decide : ¬ (22 : Fin 33) ≤ 8) h)
  · exact False.elim ((by decide : ¬ (22 : Fin 33) ≤ 9) h)
  · exact False.elim ((by decide : ¬ (22 : Fin 33) ≤ 10) h)
  · exact False.elim ((by decide : ¬ (22 : Fin 33) ≤ 11) h)
  · exact False.elim ((by decide : ¬ (22 : Fin 33) ≤ 12) h)
  · exact False.elim ((by decide : ¬ (22 : Fin 33) ≤ 13) h)
  · exact False.elim ((by decide : ¬ (22 : Fin 33) ≤ 14) h)
  · exact False.elim ((by decide : ¬ (22 : Fin 33) ≤ 15) h)
  · exact False.elim ((by decide : ¬ (22 : Fin 33) ≤ 16) h)
  · exact False.elim ((by decide : ¬ (22 : Fin 33) ≤ 17) h)
  · exact False.elim ((by decide : ¬ (22 : Fin 33) ≤ 18) h)
  · exact False.elim ((by decide : ¬ (22 : Fin 33) ≤ 19) h)
  · exact False.elim ((by decide : ¬ (22 : Fin 33) ≤ 20) h)
  · exact False.elim ((by decide : ¬ (22 : Fin 33) ≤ 21) h)
  · exact test22_22
  · exact test22_23
  · exact test22_24
  · exact test22_25
  · exact test22_26
  · exact test22_27
  · exact test22_28
  · exact test22_29
  · exact test22_30
  · exact test22_31
  · exact test22_32

check_pair test23_23 23 23
check_pair test23_24 23 24
check_pair test23_25 23 25
check_pair test23_26 23 26
check_pair test23_27 23 27
check_pair test23_28 23 28
check_pair test23_29 23 29
check_pair test23_30 23 30
check_pair test23_31 23 31
check_pair test23_32 23 32

private theorem first23 (b : Fin 33) (h : 23 ≤ b) : PairChecked 23 b := by
  fin_cases b
  · exact False.elim ((by decide : ¬ (23 : Fin 33) ≤ 0) h)
  · exact False.elim ((by decide : ¬ (23 : Fin 33) ≤ 1) h)
  · exact False.elim ((by decide : ¬ (23 : Fin 33) ≤ 2) h)
  · exact False.elim ((by decide : ¬ (23 : Fin 33) ≤ 3) h)
  · exact False.elim ((by decide : ¬ (23 : Fin 33) ≤ 4) h)
  · exact False.elim ((by decide : ¬ (23 : Fin 33) ≤ 5) h)
  · exact False.elim ((by decide : ¬ (23 : Fin 33) ≤ 6) h)
  · exact False.elim ((by decide : ¬ (23 : Fin 33) ≤ 7) h)
  · exact False.elim ((by decide : ¬ (23 : Fin 33) ≤ 8) h)
  · exact False.elim ((by decide : ¬ (23 : Fin 33) ≤ 9) h)
  · exact False.elim ((by decide : ¬ (23 : Fin 33) ≤ 10) h)
  · exact False.elim ((by decide : ¬ (23 : Fin 33) ≤ 11) h)
  · exact False.elim ((by decide : ¬ (23 : Fin 33) ≤ 12) h)
  · exact False.elim ((by decide : ¬ (23 : Fin 33) ≤ 13) h)
  · exact False.elim ((by decide : ¬ (23 : Fin 33) ≤ 14) h)
  · exact False.elim ((by decide : ¬ (23 : Fin 33) ≤ 15) h)
  · exact False.elim ((by decide : ¬ (23 : Fin 33) ≤ 16) h)
  · exact False.elim ((by decide : ¬ (23 : Fin 33) ≤ 17) h)
  · exact False.elim ((by decide : ¬ (23 : Fin 33) ≤ 18) h)
  · exact False.elim ((by decide : ¬ (23 : Fin 33) ≤ 19) h)
  · exact False.elim ((by decide : ¬ (23 : Fin 33) ≤ 20) h)
  · exact False.elim ((by decide : ¬ (23 : Fin 33) ≤ 21) h)
  · exact False.elim ((by decide : ¬ (23 : Fin 33) ≤ 22) h)
  · exact test23_23
  · exact test23_24
  · exact test23_25
  · exact test23_26
  · exact test23_27
  · exact test23_28
  · exact test23_29
  · exact test23_30
  · exact test23_31
  · exact test23_32

check_pair test24_24 24 24
check_pair test24_25 24 25
check_pair test24_26 24 26
check_pair test24_27 24 27
check_pair test24_28 24 28
check_pair test24_29 24 29
check_pair test24_30 24 30
check_pair test24_31 24 31
check_pair test24_32 24 32

private theorem first24 (b : Fin 33) (h : 24 ≤ b) : PairChecked 24 b := by
  fin_cases b
  · exact False.elim ((by decide : ¬ (24 : Fin 33) ≤ 0) h)
  · exact False.elim ((by decide : ¬ (24 : Fin 33) ≤ 1) h)
  · exact False.elim ((by decide : ¬ (24 : Fin 33) ≤ 2) h)
  · exact False.elim ((by decide : ¬ (24 : Fin 33) ≤ 3) h)
  · exact False.elim ((by decide : ¬ (24 : Fin 33) ≤ 4) h)
  · exact False.elim ((by decide : ¬ (24 : Fin 33) ≤ 5) h)
  · exact False.elim ((by decide : ¬ (24 : Fin 33) ≤ 6) h)
  · exact False.elim ((by decide : ¬ (24 : Fin 33) ≤ 7) h)
  · exact False.elim ((by decide : ¬ (24 : Fin 33) ≤ 8) h)
  · exact False.elim ((by decide : ¬ (24 : Fin 33) ≤ 9) h)
  · exact False.elim ((by decide : ¬ (24 : Fin 33) ≤ 10) h)
  · exact False.elim ((by decide : ¬ (24 : Fin 33) ≤ 11) h)
  · exact False.elim ((by decide : ¬ (24 : Fin 33) ≤ 12) h)
  · exact False.elim ((by decide : ¬ (24 : Fin 33) ≤ 13) h)
  · exact False.elim ((by decide : ¬ (24 : Fin 33) ≤ 14) h)
  · exact False.elim ((by decide : ¬ (24 : Fin 33) ≤ 15) h)
  · exact False.elim ((by decide : ¬ (24 : Fin 33) ≤ 16) h)
  · exact False.elim ((by decide : ¬ (24 : Fin 33) ≤ 17) h)
  · exact False.elim ((by decide : ¬ (24 : Fin 33) ≤ 18) h)
  · exact False.elim ((by decide : ¬ (24 : Fin 33) ≤ 19) h)
  · exact False.elim ((by decide : ¬ (24 : Fin 33) ≤ 20) h)
  · exact False.elim ((by decide : ¬ (24 : Fin 33) ≤ 21) h)
  · exact False.elim ((by decide : ¬ (24 : Fin 33) ≤ 22) h)
  · exact False.elim ((by decide : ¬ (24 : Fin 33) ≤ 23) h)
  · exact test24_24
  · exact test24_25
  · exact test24_26
  · exact test24_27
  · exact test24_28
  · exact test24_29
  · exact test24_30
  · exact test24_31
  · exact test24_32

check_pair test25_25 25 25
check_pair test25_26 25 26
check_pair test25_27 25 27
check_pair test25_28 25 28
check_pair test25_29 25 29
check_pair test25_30 25 30
check_pair test25_31 25 31
check_pair test25_32 25 32

private theorem first25 (b : Fin 33) (h : 25 ≤ b) : PairChecked 25 b := by
  fin_cases b
  · exact False.elim ((by decide : ¬ (25 : Fin 33) ≤ 0) h)
  · exact False.elim ((by decide : ¬ (25 : Fin 33) ≤ 1) h)
  · exact False.elim ((by decide : ¬ (25 : Fin 33) ≤ 2) h)
  · exact False.elim ((by decide : ¬ (25 : Fin 33) ≤ 3) h)
  · exact False.elim ((by decide : ¬ (25 : Fin 33) ≤ 4) h)
  · exact False.elim ((by decide : ¬ (25 : Fin 33) ≤ 5) h)
  · exact False.elim ((by decide : ¬ (25 : Fin 33) ≤ 6) h)
  · exact False.elim ((by decide : ¬ (25 : Fin 33) ≤ 7) h)
  · exact False.elim ((by decide : ¬ (25 : Fin 33) ≤ 8) h)
  · exact False.elim ((by decide : ¬ (25 : Fin 33) ≤ 9) h)
  · exact False.elim ((by decide : ¬ (25 : Fin 33) ≤ 10) h)
  · exact False.elim ((by decide : ¬ (25 : Fin 33) ≤ 11) h)
  · exact False.elim ((by decide : ¬ (25 : Fin 33) ≤ 12) h)
  · exact False.elim ((by decide : ¬ (25 : Fin 33) ≤ 13) h)
  · exact False.elim ((by decide : ¬ (25 : Fin 33) ≤ 14) h)
  · exact False.elim ((by decide : ¬ (25 : Fin 33) ≤ 15) h)
  · exact False.elim ((by decide : ¬ (25 : Fin 33) ≤ 16) h)
  · exact False.elim ((by decide : ¬ (25 : Fin 33) ≤ 17) h)
  · exact False.elim ((by decide : ¬ (25 : Fin 33) ≤ 18) h)
  · exact False.elim ((by decide : ¬ (25 : Fin 33) ≤ 19) h)
  · exact False.elim ((by decide : ¬ (25 : Fin 33) ≤ 20) h)
  · exact False.elim ((by decide : ¬ (25 : Fin 33) ≤ 21) h)
  · exact False.elim ((by decide : ¬ (25 : Fin 33) ≤ 22) h)
  · exact False.elim ((by decide : ¬ (25 : Fin 33) ≤ 23) h)
  · exact False.elim ((by decide : ¬ (25 : Fin 33) ≤ 24) h)
  · exact test25_25
  · exact test25_26
  · exact test25_27
  · exact test25_28
  · exact test25_29
  · exact test25_30
  · exact test25_31
  · exact test25_32

check_pair test26_26 26 26
check_pair test26_27 26 27
check_pair test26_28 26 28
check_pair test26_29 26 29
check_pair test26_30 26 30
check_pair test26_31 26 31
check_pair test26_32 26 32

private theorem first26 (b : Fin 33) (h : 26 ≤ b) : PairChecked 26 b := by
  fin_cases b
  · exact False.elim ((by decide : ¬ (26 : Fin 33) ≤ 0) h)
  · exact False.elim ((by decide : ¬ (26 : Fin 33) ≤ 1) h)
  · exact False.elim ((by decide : ¬ (26 : Fin 33) ≤ 2) h)
  · exact False.elim ((by decide : ¬ (26 : Fin 33) ≤ 3) h)
  · exact False.elim ((by decide : ¬ (26 : Fin 33) ≤ 4) h)
  · exact False.elim ((by decide : ¬ (26 : Fin 33) ≤ 5) h)
  · exact False.elim ((by decide : ¬ (26 : Fin 33) ≤ 6) h)
  · exact False.elim ((by decide : ¬ (26 : Fin 33) ≤ 7) h)
  · exact False.elim ((by decide : ¬ (26 : Fin 33) ≤ 8) h)
  · exact False.elim ((by decide : ¬ (26 : Fin 33) ≤ 9) h)
  · exact False.elim ((by decide : ¬ (26 : Fin 33) ≤ 10) h)
  · exact False.elim ((by decide : ¬ (26 : Fin 33) ≤ 11) h)
  · exact False.elim ((by decide : ¬ (26 : Fin 33) ≤ 12) h)
  · exact False.elim ((by decide : ¬ (26 : Fin 33) ≤ 13) h)
  · exact False.elim ((by decide : ¬ (26 : Fin 33) ≤ 14) h)
  · exact False.elim ((by decide : ¬ (26 : Fin 33) ≤ 15) h)
  · exact False.elim ((by decide : ¬ (26 : Fin 33) ≤ 16) h)
  · exact False.elim ((by decide : ¬ (26 : Fin 33) ≤ 17) h)
  · exact False.elim ((by decide : ¬ (26 : Fin 33) ≤ 18) h)
  · exact False.elim ((by decide : ¬ (26 : Fin 33) ≤ 19) h)
  · exact False.elim ((by decide : ¬ (26 : Fin 33) ≤ 20) h)
  · exact False.elim ((by decide : ¬ (26 : Fin 33) ≤ 21) h)
  · exact False.elim ((by decide : ¬ (26 : Fin 33) ≤ 22) h)
  · exact False.elim ((by decide : ¬ (26 : Fin 33) ≤ 23) h)
  · exact False.elim ((by decide : ¬ (26 : Fin 33) ≤ 24) h)
  · exact False.elim ((by decide : ¬ (26 : Fin 33) ≤ 25) h)
  · exact test26_26
  · exact test26_27
  · exact test26_28
  · exact test26_29
  · exact test26_30
  · exact test26_31
  · exact test26_32

check_pair test27_27 27 27
check_pair test27_28 27 28
check_pair test27_29 27 29
check_pair test27_30 27 30
check_pair test27_31 27 31
check_pair test27_32 27 32

private theorem first27 (b : Fin 33) (h : 27 ≤ b) : PairChecked 27 b := by
  fin_cases b
  · exact False.elim ((by decide : ¬ (27 : Fin 33) ≤ 0) h)
  · exact False.elim ((by decide : ¬ (27 : Fin 33) ≤ 1) h)
  · exact False.elim ((by decide : ¬ (27 : Fin 33) ≤ 2) h)
  · exact False.elim ((by decide : ¬ (27 : Fin 33) ≤ 3) h)
  · exact False.elim ((by decide : ¬ (27 : Fin 33) ≤ 4) h)
  · exact False.elim ((by decide : ¬ (27 : Fin 33) ≤ 5) h)
  · exact False.elim ((by decide : ¬ (27 : Fin 33) ≤ 6) h)
  · exact False.elim ((by decide : ¬ (27 : Fin 33) ≤ 7) h)
  · exact False.elim ((by decide : ¬ (27 : Fin 33) ≤ 8) h)
  · exact False.elim ((by decide : ¬ (27 : Fin 33) ≤ 9) h)
  · exact False.elim ((by decide : ¬ (27 : Fin 33) ≤ 10) h)
  · exact False.elim ((by decide : ¬ (27 : Fin 33) ≤ 11) h)
  · exact False.elim ((by decide : ¬ (27 : Fin 33) ≤ 12) h)
  · exact False.elim ((by decide : ¬ (27 : Fin 33) ≤ 13) h)
  · exact False.elim ((by decide : ¬ (27 : Fin 33) ≤ 14) h)
  · exact False.elim ((by decide : ¬ (27 : Fin 33) ≤ 15) h)
  · exact False.elim ((by decide : ¬ (27 : Fin 33) ≤ 16) h)
  · exact False.elim ((by decide : ¬ (27 : Fin 33) ≤ 17) h)
  · exact False.elim ((by decide : ¬ (27 : Fin 33) ≤ 18) h)
  · exact False.elim ((by decide : ¬ (27 : Fin 33) ≤ 19) h)
  · exact False.elim ((by decide : ¬ (27 : Fin 33) ≤ 20) h)
  · exact False.elim ((by decide : ¬ (27 : Fin 33) ≤ 21) h)
  · exact False.elim ((by decide : ¬ (27 : Fin 33) ≤ 22) h)
  · exact False.elim ((by decide : ¬ (27 : Fin 33) ≤ 23) h)
  · exact False.elim ((by decide : ¬ (27 : Fin 33) ≤ 24) h)
  · exact False.elim ((by decide : ¬ (27 : Fin 33) ≤ 25) h)
  · exact False.elim ((by decide : ¬ (27 : Fin 33) ≤ 26) h)
  · exact test27_27
  · exact test27_28
  · exact test27_29
  · exact test27_30
  · exact test27_31
  · exact test27_32

check_pair test28_28 28 28
check_pair test28_29 28 29
check_pair test28_30 28 30
check_pair test28_31 28 31
check_pair test28_32 28 32

private theorem first28 (b : Fin 33) (h : 28 ≤ b) : PairChecked 28 b := by
  fin_cases b
  · exact False.elim ((by decide : ¬ (28 : Fin 33) ≤ 0) h)
  · exact False.elim ((by decide : ¬ (28 : Fin 33) ≤ 1) h)
  · exact False.elim ((by decide : ¬ (28 : Fin 33) ≤ 2) h)
  · exact False.elim ((by decide : ¬ (28 : Fin 33) ≤ 3) h)
  · exact False.elim ((by decide : ¬ (28 : Fin 33) ≤ 4) h)
  · exact False.elim ((by decide : ¬ (28 : Fin 33) ≤ 5) h)
  · exact False.elim ((by decide : ¬ (28 : Fin 33) ≤ 6) h)
  · exact False.elim ((by decide : ¬ (28 : Fin 33) ≤ 7) h)
  · exact False.elim ((by decide : ¬ (28 : Fin 33) ≤ 8) h)
  · exact False.elim ((by decide : ¬ (28 : Fin 33) ≤ 9) h)
  · exact False.elim ((by decide : ¬ (28 : Fin 33) ≤ 10) h)
  · exact False.elim ((by decide : ¬ (28 : Fin 33) ≤ 11) h)
  · exact False.elim ((by decide : ¬ (28 : Fin 33) ≤ 12) h)
  · exact False.elim ((by decide : ¬ (28 : Fin 33) ≤ 13) h)
  · exact False.elim ((by decide : ¬ (28 : Fin 33) ≤ 14) h)
  · exact False.elim ((by decide : ¬ (28 : Fin 33) ≤ 15) h)
  · exact False.elim ((by decide : ¬ (28 : Fin 33) ≤ 16) h)
  · exact False.elim ((by decide : ¬ (28 : Fin 33) ≤ 17) h)
  · exact False.elim ((by decide : ¬ (28 : Fin 33) ≤ 18) h)
  · exact False.elim ((by decide : ¬ (28 : Fin 33) ≤ 19) h)
  · exact False.elim ((by decide : ¬ (28 : Fin 33) ≤ 20) h)
  · exact False.elim ((by decide : ¬ (28 : Fin 33) ≤ 21) h)
  · exact False.elim ((by decide : ¬ (28 : Fin 33) ≤ 22) h)
  · exact False.elim ((by decide : ¬ (28 : Fin 33) ≤ 23) h)
  · exact False.elim ((by decide : ¬ (28 : Fin 33) ≤ 24) h)
  · exact False.elim ((by decide : ¬ (28 : Fin 33) ≤ 25) h)
  · exact False.elim ((by decide : ¬ (28 : Fin 33) ≤ 26) h)
  · exact False.elim ((by decide : ¬ (28 : Fin 33) ≤ 27) h)
  · exact test28_28
  · exact test28_29
  · exact test28_30
  · exact test28_31
  · exact test28_32

check_pair test29_29 29 29
check_pair test29_30 29 30
check_pair test29_31 29 31
check_pair test29_32 29 32

private theorem first29 (b : Fin 33) (h : 29 ≤ b) : PairChecked 29 b := by
  fin_cases b
  · exact False.elim ((by decide : ¬ (29 : Fin 33) ≤ 0) h)
  · exact False.elim ((by decide : ¬ (29 : Fin 33) ≤ 1) h)
  · exact False.elim ((by decide : ¬ (29 : Fin 33) ≤ 2) h)
  · exact False.elim ((by decide : ¬ (29 : Fin 33) ≤ 3) h)
  · exact False.elim ((by decide : ¬ (29 : Fin 33) ≤ 4) h)
  · exact False.elim ((by decide : ¬ (29 : Fin 33) ≤ 5) h)
  · exact False.elim ((by decide : ¬ (29 : Fin 33) ≤ 6) h)
  · exact False.elim ((by decide : ¬ (29 : Fin 33) ≤ 7) h)
  · exact False.elim ((by decide : ¬ (29 : Fin 33) ≤ 8) h)
  · exact False.elim ((by decide : ¬ (29 : Fin 33) ≤ 9) h)
  · exact False.elim ((by decide : ¬ (29 : Fin 33) ≤ 10) h)
  · exact False.elim ((by decide : ¬ (29 : Fin 33) ≤ 11) h)
  · exact False.elim ((by decide : ¬ (29 : Fin 33) ≤ 12) h)
  · exact False.elim ((by decide : ¬ (29 : Fin 33) ≤ 13) h)
  · exact False.elim ((by decide : ¬ (29 : Fin 33) ≤ 14) h)
  · exact False.elim ((by decide : ¬ (29 : Fin 33) ≤ 15) h)
  · exact False.elim ((by decide : ¬ (29 : Fin 33) ≤ 16) h)
  · exact False.elim ((by decide : ¬ (29 : Fin 33) ≤ 17) h)
  · exact False.elim ((by decide : ¬ (29 : Fin 33) ≤ 18) h)
  · exact False.elim ((by decide : ¬ (29 : Fin 33) ≤ 19) h)
  · exact False.elim ((by decide : ¬ (29 : Fin 33) ≤ 20) h)
  · exact False.elim ((by decide : ¬ (29 : Fin 33) ≤ 21) h)
  · exact False.elim ((by decide : ¬ (29 : Fin 33) ≤ 22) h)
  · exact False.elim ((by decide : ¬ (29 : Fin 33) ≤ 23) h)
  · exact False.elim ((by decide : ¬ (29 : Fin 33) ≤ 24) h)
  · exact False.elim ((by decide : ¬ (29 : Fin 33) ≤ 25) h)
  · exact False.elim ((by decide : ¬ (29 : Fin 33) ≤ 26) h)
  · exact False.elim ((by decide : ¬ (29 : Fin 33) ≤ 27) h)
  · exact False.elim ((by decide : ¬ (29 : Fin 33) ≤ 28) h)
  · exact test29_29
  · exact test29_30
  · exact test29_31
  · exact test29_32

check_pair test30_30 30 30
check_pair test30_31 30 31
check_pair test30_32 30 32

private theorem first30 (b : Fin 33) (h : 30 ≤ b) : PairChecked 30 b := by
  fin_cases b
  · exact False.elim ((by decide : ¬ (30 : Fin 33) ≤ 0) h)
  · exact False.elim ((by decide : ¬ (30 : Fin 33) ≤ 1) h)
  · exact False.elim ((by decide : ¬ (30 : Fin 33) ≤ 2) h)
  · exact False.elim ((by decide : ¬ (30 : Fin 33) ≤ 3) h)
  · exact False.elim ((by decide : ¬ (30 : Fin 33) ≤ 4) h)
  · exact False.elim ((by decide : ¬ (30 : Fin 33) ≤ 5) h)
  · exact False.elim ((by decide : ¬ (30 : Fin 33) ≤ 6) h)
  · exact False.elim ((by decide : ¬ (30 : Fin 33) ≤ 7) h)
  · exact False.elim ((by decide : ¬ (30 : Fin 33) ≤ 8) h)
  · exact False.elim ((by decide : ¬ (30 : Fin 33) ≤ 9) h)
  · exact False.elim ((by decide : ¬ (30 : Fin 33) ≤ 10) h)
  · exact False.elim ((by decide : ¬ (30 : Fin 33) ≤ 11) h)
  · exact False.elim ((by decide : ¬ (30 : Fin 33) ≤ 12) h)
  · exact False.elim ((by decide : ¬ (30 : Fin 33) ≤ 13) h)
  · exact False.elim ((by decide : ¬ (30 : Fin 33) ≤ 14) h)
  · exact False.elim ((by decide : ¬ (30 : Fin 33) ≤ 15) h)
  · exact False.elim ((by decide : ¬ (30 : Fin 33) ≤ 16) h)
  · exact False.elim ((by decide : ¬ (30 : Fin 33) ≤ 17) h)
  · exact False.elim ((by decide : ¬ (30 : Fin 33) ≤ 18) h)
  · exact False.elim ((by decide : ¬ (30 : Fin 33) ≤ 19) h)
  · exact False.elim ((by decide : ¬ (30 : Fin 33) ≤ 20) h)
  · exact False.elim ((by decide : ¬ (30 : Fin 33) ≤ 21) h)
  · exact False.elim ((by decide : ¬ (30 : Fin 33) ≤ 22) h)
  · exact False.elim ((by decide : ¬ (30 : Fin 33) ≤ 23) h)
  · exact False.elim ((by decide : ¬ (30 : Fin 33) ≤ 24) h)
  · exact False.elim ((by decide : ¬ (30 : Fin 33) ≤ 25) h)
  · exact False.elim ((by decide : ¬ (30 : Fin 33) ≤ 26) h)
  · exact False.elim ((by decide : ¬ (30 : Fin 33) ≤ 27) h)
  · exact False.elim ((by decide : ¬ (30 : Fin 33) ≤ 28) h)
  · exact False.elim ((by decide : ¬ (30 : Fin 33) ≤ 29) h)
  · exact test30_30
  · exact test30_31
  · exact test30_32

check_pair test31_31 31 31
check_pair test31_32 31 32

private theorem first31 (b : Fin 33) (h : 31 ≤ b) : PairChecked 31 b := by
  fin_cases b
  · exact False.elim ((by decide : ¬ (31 : Fin 33) ≤ 0) h)
  · exact False.elim ((by decide : ¬ (31 : Fin 33) ≤ 1) h)
  · exact False.elim ((by decide : ¬ (31 : Fin 33) ≤ 2) h)
  · exact False.elim ((by decide : ¬ (31 : Fin 33) ≤ 3) h)
  · exact False.elim ((by decide : ¬ (31 : Fin 33) ≤ 4) h)
  · exact False.elim ((by decide : ¬ (31 : Fin 33) ≤ 5) h)
  · exact False.elim ((by decide : ¬ (31 : Fin 33) ≤ 6) h)
  · exact False.elim ((by decide : ¬ (31 : Fin 33) ≤ 7) h)
  · exact False.elim ((by decide : ¬ (31 : Fin 33) ≤ 8) h)
  · exact False.elim ((by decide : ¬ (31 : Fin 33) ≤ 9) h)
  · exact False.elim ((by decide : ¬ (31 : Fin 33) ≤ 10) h)
  · exact False.elim ((by decide : ¬ (31 : Fin 33) ≤ 11) h)
  · exact False.elim ((by decide : ¬ (31 : Fin 33) ≤ 12) h)
  · exact False.elim ((by decide : ¬ (31 : Fin 33) ≤ 13) h)
  · exact False.elim ((by decide : ¬ (31 : Fin 33) ≤ 14) h)
  · exact False.elim ((by decide : ¬ (31 : Fin 33) ≤ 15) h)
  · exact False.elim ((by decide : ¬ (31 : Fin 33) ≤ 16) h)
  · exact False.elim ((by decide : ¬ (31 : Fin 33) ≤ 17) h)
  · exact False.elim ((by decide : ¬ (31 : Fin 33) ≤ 18) h)
  · exact False.elim ((by decide : ¬ (31 : Fin 33) ≤ 19) h)
  · exact False.elim ((by decide : ¬ (31 : Fin 33) ≤ 20) h)
  · exact False.elim ((by decide : ¬ (31 : Fin 33) ≤ 21) h)
  · exact False.elim ((by decide : ¬ (31 : Fin 33) ≤ 22) h)
  · exact False.elim ((by decide : ¬ (31 : Fin 33) ≤ 23) h)
  · exact False.elim ((by decide : ¬ (31 : Fin 33) ≤ 24) h)
  · exact False.elim ((by decide : ¬ (31 : Fin 33) ≤ 25) h)
  · exact False.elim ((by decide : ¬ (31 : Fin 33) ≤ 26) h)
  · exact False.elim ((by decide : ¬ (31 : Fin 33) ≤ 27) h)
  · exact False.elim ((by decide : ¬ (31 : Fin 33) ≤ 28) h)
  · exact False.elim ((by decide : ¬ (31 : Fin 33) ≤ 29) h)
  · exact False.elim ((by decide : ¬ (31 : Fin 33) ≤ 30) h)
  · exact test31_31
  · exact test31_32

check_pair test32_32 32 32

private theorem first32 (b : Fin 33) (h : 32 ≤ b) : PairChecked 32 b := by
  fin_cases b
  · exact False.elim ((by decide : ¬ (32 : Fin 33) ≤ 0) h)
  · exact False.elim ((by decide : ¬ (32 : Fin 33) ≤ 1) h)
  · exact False.elim ((by decide : ¬ (32 : Fin 33) ≤ 2) h)
  · exact False.elim ((by decide : ¬ (32 : Fin 33) ≤ 3) h)
  · exact False.elim ((by decide : ¬ (32 : Fin 33) ≤ 4) h)
  · exact False.elim ((by decide : ¬ (32 : Fin 33) ≤ 5) h)
  · exact False.elim ((by decide : ¬ (32 : Fin 33) ≤ 6) h)
  · exact False.elim ((by decide : ¬ (32 : Fin 33) ≤ 7) h)
  · exact False.elim ((by decide : ¬ (32 : Fin 33) ≤ 8) h)
  · exact False.elim ((by decide : ¬ (32 : Fin 33) ≤ 9) h)
  · exact False.elim ((by decide : ¬ (32 : Fin 33) ≤ 10) h)
  · exact False.elim ((by decide : ¬ (32 : Fin 33) ≤ 11) h)
  · exact False.elim ((by decide : ¬ (32 : Fin 33) ≤ 12) h)
  · exact False.elim ((by decide : ¬ (32 : Fin 33) ≤ 13) h)
  · exact False.elim ((by decide : ¬ (32 : Fin 33) ≤ 14) h)
  · exact False.elim ((by decide : ¬ (32 : Fin 33) ≤ 15) h)
  · exact False.elim ((by decide : ¬ (32 : Fin 33) ≤ 16) h)
  · exact False.elim ((by decide : ¬ (32 : Fin 33) ≤ 17) h)
  · exact False.elim ((by decide : ¬ (32 : Fin 33) ≤ 18) h)
  · exact False.elim ((by decide : ¬ (32 : Fin 33) ≤ 19) h)
  · exact False.elim ((by decide : ¬ (32 : Fin 33) ≤ 20) h)
  · exact False.elim ((by decide : ¬ (32 : Fin 33) ≤ 21) h)
  · exact False.elim ((by decide : ¬ (32 : Fin 33) ≤ 22) h)
  · exact False.elim ((by decide : ¬ (32 : Fin 33) ≤ 23) h)
  · exact False.elim ((by decide : ¬ (32 : Fin 33) ≤ 24) h)
  · exact False.elim ((by decide : ¬ (32 : Fin 33) ≤ 25) h)
  · exact False.elim ((by decide : ¬ (32 : Fin 33) ≤ 26) h)
  · exact False.elim ((by decide : ¬ (32 : Fin 33) ≤ 27) h)
  · exact False.elim ((by decide : ¬ (32 : Fin 33) ≤ 28) h)
  · exact False.elim ((by decide : ¬ (32 : Fin 33) ≤ 29) h)
  · exact False.elim ((by decide : ¬ (32 : Fin 33) ≤ 30) h)
  · exact False.elim ((by decide : ¬ (32 : Fin 33) ≤ 31) h)
  · exact test32_32

private theorem pair_checked (a b : Fin 33) (h : a ≤ b) : PairChecked a b := by
  fin_cases a
  · exact first00 b h
  · exact first01 b h
  · exact first02 b h
  · exact first03 b h
  · exact first04 b h
  · exact first05 b h
  · exact first06 b h
  · exact first07 b h
  · exact first08 b h
  · exact first09 b h
  · exact first10 b h
  · exact first11 b h
  · exact first12 b h
  · exact first13 b h
  · exact first14 b h
  · exact first15 b h
  · exact first16 b h
  · exact first17 b h
  · exact first18 b h
  · exact first19 b h
  · exact first20 b h
  · exact first21 b h
  · exact first22 b h
  · exact first23 b h
  · exact first24 b h
  · exact first25 b h
  · exact first26 b h
  · exact first27 b h
  · exact first28 b h
  · exact first29 b h
  · exact first30 b h
  · exact first31 b h
  · exact first32 b h

private theorem row_checked (final : Bool) (a : Fin 33) : rowCounts final a =
    (after a).foldr (fun b r => addCounts (expectedPair final a b) r) (0,0,0) := by
  rw [row_from_pairs]
  have h (xs : List (Fin 33)) (hx : ∀ b ∈ xs, a ≤ b) :
      xs.foldr (fun b r => addCounts (pairCounts final a b) r) (0,0,0) =
      xs.foldr (fun b r => addCounts (expectedPair final a b) r) (0,0,0) := by
    induction xs with
    | nil => rfl
    | cons b bs ih =>
      simp only [List.foldr_cons,pair_checked a b (hx b List.mem_cons_self) final,
        ih (fun j hj => hx j (List.mem_cons_of_mem _ hj))]
  exact h _ (fun b hb => of_decide_eq_true (List.mem_filter.mp hb).2)

theorem baseline_checked : counts (quartics.map (sign false)) = (3197,0,55708) := by
  rw [counts_pieces]
  simp_rw [row_checked]
  decide +kernel

theorem selected_checked : counts (quartics.map (sign true)) = (5755,0,53150) := by
  rw [counts_pieces]
  simp_rw [row_checked]
  decide +kernel

end Sarkozy.RecordInduction.Selected.Restoration.Census
