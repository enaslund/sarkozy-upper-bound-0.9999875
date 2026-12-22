module

public import Supplement.HistoricalFull.FourCols20Part00
public import Supplement.HistoricalFull.FourCols20Part01
public import Supplement.HistoricalFull.FourCols20Part02
public import Supplement.HistoricalFull.FourCols20Part03
public import Supplement.HistoricalFull.FourCols20Part04
public import Supplement.HistoricalFull.FourCols20Part05
public import Supplement.HistoricalFull.FourCols20Part06
public import Supplement.HistoricalFull.FourCols20Part07
public import Supplement.HistoricalFull.FourCols20Part08
public import Supplement.HistoricalFull.FourCols20Part09
public import Supplement.HistoricalFull.FourCols20Part10
public import Supplement.HistoricalFull.FourCols20Part11
public import Supplement.HistoricalFull.FourCols20Part12
public import Supplement.HistoricalFull.FourCols20Part13
public import Supplement.HistoricalFull.FourCols20Part14
public import Supplement.HistoricalFull.FourCols20Part15
public import Supplement.ColumnData20

/-! The last four columns of the LL20 historical forest. -/

@[expose] public section

namespace Sarkozy.HistoricalFull.FourCols20
open Supplement.PartitionData Supplement.AnchorPrice

noncomputable def lastTwo : Block .ll20 :=
  ofReplay .ll20 73325648011 74013609986 1046525 Columns20.tokens Columns20.summary
    Columns20.expected Columns20.first_token Columns20.accepted
    Columns20.last_checked Columns20.counts.2 Columns20.weights_checked

noncomputable def block : Block .ll20 :=
  (Block.join
    (Block.join
      (Block.join
        (Block.join
          FourCols20Part00.block
          FourCols20Part01.block (by decide +kernel))
        (Block.join
          FourCols20Part02.block
          FourCols20Part03.block (by decide +kernel)) (by decide +kernel))
      (Block.join
        (Block.join
          FourCols20Part04.block
          FourCols20Part05.block (by decide +kernel))
        (Block.join
          FourCols20Part06.block
          FourCols20Part07.block (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (Block.join
      (Block.join
        (Block.join
          FourCols20Part08.block
          FourCols20Part09.block (by decide +kernel))
        (Block.join
          FourCols20Part10.block
          FourCols20Part11.block (by decide +kernel)) (by decide +kernel))
      (Block.join
        (Block.join
          FourCols20Part12.block
          FourCols20Part13.block (by decide +kernel))
        (Block.join
          FourCols20Part14.block
          (Block.join
            FourCols20Part15.block
            lastTwo (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))

end Sarkozy.HistoricalFull.FourCols20
