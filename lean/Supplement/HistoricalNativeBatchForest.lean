module

public import Supplement.HistoricalNativeReceipt
public import Supplement.HistoricalOriginalArchive

/-! Independently closed batches can recalculate one archive interval in any
binary grouping. Its successive physical boundary keys have to match; the
mass and each of the 144 prices are added at the same join. -/
@[expose] public section
namespace Sarkozy.F3Kernel.Executable.Archive

open Sarkozy.RecordInduction.UpperPrime.RootFrame.HistoricalGrid
open Sarkozy.HistoricalHigh Sarkozy.HistoricalAssembly Sarkozy.HistoricalForest Sarkozy.Supplement.AnchorPrice

/-- A leaf of this tree is a closed archive run. Two runs combine only at
a common exclusive boundary. The indices retain every computed quantity. -/
inductive BatchForest (c : Cut) : Nat → Nat → Nat → Table → HighTable → Prop where
  | checked (lo : Nat) (xs : List ArchiveSlice) (final : St)
      (pass : checkArchive (constants c) xs (startState lo)=some final)
      (closed : final.cur=none ∧ final.stack=[] ∧ final.cmass=final.lmass) :
      BatchForest c lo final.last final.cmass
        (fun j i b => readPrice (gridTotals (archiveBases c) (archiveTable xs)) j.val i b)
        (fun j i b => readPrice (gridTotals (archiveBases c) (archiveTable xs)) (19+j.val) i b)
  | join {lo mid hi m n : Nat} {u v : Table} {a b : HighTable}
      (left : BatchForest c lo mid m u a) (right : BatchForest c mid hi n v b) :
      BatchForest c lo hi (m+n) (add u v) (fun j i p => a j i p + b j i p)

theorem BatchForest.span {c : Cut} {lo hi mass : Nat} {low : Table} {high : HighTable}
    (tree : BatchForest c lo hi mass low high) : Span c lo hi mass low high := by
  induction tree with
  | checked l xs final pass closed => exact span_of_archive c l xs final pass closed
  | join _ _ left right => exact left.join right

/-- Supplying independently evaluated batches at the original endpoints and
exact integer sums suffices for the token condition of the cardinality theorem. -/
theorem original_of_batches (c : Sarkozy.RecordInduction.UpperPrime.RootFrame.Cut)
    (batches : BatchForest (histCut c) (headEnd (histCut c)) 67705372674 (gapMass (histCut c))
      (lowRoom (histCut c)) (highRoom (histCut c))) :
    ∃ blocks, acceptsGap (histCut c) blocks=true :=
  accepts_original c batches.span

end Sarkozy.F3Kernel.Executable.Archive
