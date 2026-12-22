module

public import Supplement.HistoricalExecutablePrices
public import Supplement.SelectedUpperRootHistoricalSpan
import all Supplement.PartitionDataProjection

/-! Recover a physical historical span from the batches accepted by the
executable checker. Every one of the 144 prices belongs to the same input
tokens and the same histogram, irrespective of how the tokens were split. -/
@[expose] public section
namespace Sarkozy.F3Kernel.Executable
open Sarkozy.HistoricalSegments Sarkozy.HistoricalForest Sarkozy.HistoricalAssembly Sarkozy.HistoricalHigh
open Sarkozy.Supplement.AnchorPrice Sarkozy.Supplement.PartitionData Sarkozy.UpperCapsPaper

structure Slice where
  tokens : List Nat
  rows : List HistogramRow

def checkSlices (G : Consts) : List Slice → St → Option St
  | [],s => some s
  | x::xs,s => (checkSegment G x.tokens s x.rows).bind (checkSlices G xs)

theorem checkSlices_sound {G : Consts} {xs : List Slice} {s final : St}
    (hc : checkSlices G xs s=some final) :
    Segment G profileKey s final (xs.flatMap Slice.tokens) (((xs.flatMap Slice.rows).map HistogramRow.expand).map profileKey) := by
  induction xs generalizing s with
  | nil =>
    have h : s=final := Option.some.inj hc
    subst final
    exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    cases hx : checkSegment G x.tokens s x.rows with
    | none => simp only [checkSlices,hx,Option.bind_none] at hc;cases hc
    | some m =>
      have sub := ih (by simpa only [checkSlices,hx,Option.bind_some] using hc)
      simpa only [List.flatMap_cons,List.map_append] using (checkSegment_sound hx).append sub

def histogramPrice (hist : List (HistogramRow × ℕ)) (a : Basis) (k : ℕ) (b : Bool) : ℕ :=
  (hist.map (fun (r,n) => if r.size=k ∧ decide (r.exponent%2=1)=b then n*numerator a.base r else 0)).sum

private theorem projected_parity (G : Consts) (s : St) (ts : List ℕ) (rs : List HistogramRow)
    (hist : List (HistogramRow × ℕ))
    (checked : (profilesAt G s ts).map profileKey=(rs.map HistogramRow.expand).map profileKey)
    (counts : rs.Perm (expanded hist)) (a : Basis) (k : ℕ) (b : Bool) :
    paritySum (profilesAt G s ts) a.base k b = histogramPrice hist a k b := by
  exact (profiles_parity a.base k b _ _ checked).trans ((expanded_parity rs a.base k b).trans
    (((counts.map (fun r => r.contribution a.base k b)).sum_eq).trans (grouped_price a hist k b)))

/-- A successful run through all slices issues a single ordered span.
The histogram may be listed in any order. Its multiplicities must match
the accepted leaf rows including their witness sizes and exponents. -/
theorem span_of_batches (c : Cut) (lo : ℕ) (xs : List Slice) (final : St)
    (hist : List (HistogramRow × ℕ))
    (pass : checkSlices (constants c) xs (startState lo)=some final)
    (closed : final.cur=none ∧ final.stack=[] ∧ final.cmass=final.lmass)
    (counts : (xs.flatMap Slice.rows).Perm (expanded hist)) :
    Span c lo final.last final.cmass
      (fun j i b => histogramPrice hist (basisAt c j) (i.val+2) b)
      (fun j i b => histogramPrice hist (row c j).basis (i.val+2) b) := by
  let ts := xs.flatMap Slice.tokens
  let raw := xs.flatMap Slice.rows
  have seg := checkSlices_sound pass
  let m : Summary := ⟨final.s2,final.s3,final.s4,final.cmass,final.nl,final.last⟩
  have chk : chunk (constants c) lo ts=some m := chunk_of_run seg.transition closed.1 closed.2.1 closed.2.2
  have eq (a : Basis) (k : ℕ) (b : Bool) :=
    projected_parity (constants c) (startState lo) ts raw hist seg.values counts a k b
  refine ⟨[⟨ts,m⟩],⟨⟨chk,trivial⟩,rfl,by simp [chunksMass,m],?_⟩,?_⟩
  · funext j i b
    have hb := eq (basisAt c j) (i.val+2) b
    cases b <;> simpa only [totals,chunksOutputs,List.append_nil,weightSum,evenAt,oddAt,
      Bool.false_eq_true,ite_false,ite_true,profilesAt,paritySum,List.map_map,Function.comp_def] using hb
  · intro j i b
    have hb := eq (row c j).basis (i.val+2) b
    cases b <;> simpa only [charge,chunksOutputs,List.append_nil,weightSum,even,odd,
      Bool.false_eq_true,ite_false,ite_true,profilesAt,paritySum,List.map_map,Function.comp_def] using hb

end Sarkozy.F3Kernel.Executable
