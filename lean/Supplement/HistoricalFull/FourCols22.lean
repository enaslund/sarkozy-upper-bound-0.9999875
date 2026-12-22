module

public import Supplement.HistoricalFull.FourCols22Part00
public import Supplement.HistoricalFull.FourCols22Part01
public import Supplement.HistoricalFull.FourCols22Part02
public import Supplement.HistoricalFull.FourCols22Part03
public import Supplement.HistoricalFull.FourCols22Part04
public import Supplement.HistoricalFull.FourCols22Part05
public import Supplement.HistoricalFull.FourCols22Part06
public import Supplement.HistoricalFull.FourCols22Part07
public import Supplement.HistoricalFull.FourCols22Part08
public import Supplement.HistoricalFull.FourCols22Part09
public import Supplement.HistoricalFull.FourCols22Part10
public import Supplement.ColumnData22

/-! The last four columns of the LL22 historical forest. -/

@[expose] public section

namespace Sarkozy.HistoricalFull.FourCols22
open Supplement.PartitionData Supplement.AnchorPrice

noncomputable def lastTwo : Block .ll22 :=
  ofReplay .ll22 73057179785 74147823618 1046521 Columns22.tokens Columns22.summary
    Columns22.expected Columns22.first_token Columns22.accepted
    Columns22.last_checked Columns22.counts.2 Columns22.weights_checked

noncomputable def block : Block .ll22 :=
  (Block.join
    (Block.join
      (Block.join
        FourCols22Part00.block
        (Block.join
          FourCols22Part01.block
          FourCols22Part02.block (by decide +kernel)) (by decide +kernel))
      (Block.join
        FourCols22Part03.block
        (Block.join
          FourCols22Part04.block
          FourCols22Part05.block (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (Block.join
      (Block.join
        FourCols22Part06.block
        (Block.join
          FourCols22Part07.block
          FourCols22Part08.block (by decide +kernel)) (by decide +kernel))
      (Block.join
        FourCols22Part09.block
        (Block.join
          FourCols22Part10.block
          lastTwo (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))

end Sarkozy.HistoricalFull.FourCols22
