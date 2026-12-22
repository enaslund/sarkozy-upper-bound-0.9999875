module

public import Supplement.SelectedOrdinaryCompressedMatch00
public import Supplement.SelectedOrdinaryCompressedMatch01
public import Supplement.SelectedOrdinaryCompressedMatch02
public import Supplement.SelectedOrdinaryCompressedMatch03
public import Supplement.SelectedOrdinaryCompressedMatch04
public import Supplement.SelectedOrdinaryCompressedMatch05
public import Supplement.SelectedOrdinaryCompressedMatch06
public import Supplement.SelectedOrdinaryCompressedMatch07
public import Supplement.SelectedOrdinaryCompressedMatch08
public import Supplement.SelectedOrdinaryCompressedMatch09
public import Supplement.SelectedOrdinaryCompressedMatch10
public import Supplement.SelectedOrdinaryCompressedMatch11
public import Supplement.SelectedOrdinaryCompressedFold00
public import Supplement.SelectedOrdinaryCompressedFold01
public import Supplement.SelectedOrdinaryCompressedFold02
public import Supplement.SelectedOrdinaryCompressedFold03
public import Supplement.SelectedOrdinaryCompressedFold04
public import Supplement.SelectedOrdinaryCompressedFold05
public import Supplement.SelectedOrdinaryCompressedFold06
public import Supplement.SelectedOrdinaryCompressedFold07
public import Supplement.SelectedOrdinaryCompressedFold08
public import Supplement.SelectedOrdinaryCompressedFold09
public import Supplement.SelectedOrdinaryCompressedFold10
public import Supplement.SelectedOrdinaryCompressedFold11
public import Supplement.SelectedOrdinaryCompressedBound

/-! The full twelve-site physical nonstar prices, using individually replayed columns. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Compressed
open Finset
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem groups (d : Bool) (e : Edge) (he : e∈physical d) : groupSum d e=expected d e := by
  rcases e with ⟨i,j⟩
  cases d
  · fin_cases j
    · exact check_Match00 i he
    · exact check_Match01 i he
    · exact check_Match02 i he
    · exact check_Match03 i he
    · exact check_Match04 i he
    · exact check_Match05 i he
    · exact check_Match06 i he
    · exact check_Match07 i he
    · exact check_Match08 i he
    · exact check_Match09 i he
    · exact check_Match10 i he
    · exact check_Match11 i he
  · fin_cases j
    · exact check_Fold00 i he
    · exact check_Fold01 i he
    · exact check_Fold02 i he
    · exact check_Fold03 i he
    · exact check_Fold04 i he
    · exact check_Fold05 i he
    · exact check_Fold06 i he
    · exact check_Fold07 i he
    · exact check_Fold08 i he
    · exact check_Fold09 i he
    · exact check_Fold10 i he
    · exact check_Fold11 i he

theorem price_total (d : Bool) : ∑e∈physical d,groupSum d e=total d :=
  (sum_congr rfl fun e he=>groups d e he).trans (table_sum d)

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Compressed
