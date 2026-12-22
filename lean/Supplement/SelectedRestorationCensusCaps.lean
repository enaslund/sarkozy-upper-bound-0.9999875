module

public import Supplement.SelectedRestorationCensusData
public import Supplement.SelectedRestorationCensusLogs
public import Sarkozy.PaperNumbers.Histogram
public import Sarkozy.AnalyticCells.All

/-! Reconstruction of the assigned log caps. The first 28 use the largest
occupied bucket. For the last five the exact 52-decimal cap is certified
against every physical geometric cell and a maximizing right endpoint. -/
@[expose] public section

namespace Sarkozy.RecordInduction.Selected.Restoration.Census

open Sarkozy.Certificates Sarkozy.PaperNumbers Sarkozy.AnalyticCells Sarkozy.PartV Sarkozy.Misc

def largestBucket (i : Fin 33) :=
  ((partsIn i).flatMap fun j => (histN j).map Prod.fst).foldl max 0

set_option maxRecDepth 100000 in
theorem histogram_caps : ∀ i : Fin 33, i.val < 28 →
    (data i).logCap = (largestBucket i:ℚ)*570/65536 := by decide +kernel

set_option maxRecDepth 100000 in
theorem mixed_histogram_cap : (largestBucket 28:ℚ)*570/65536 ≤ (data 28).logCap := by decide +kernel

def LogEdge.expProof (e : LogEdge) (right : Bool) : ExpWitness :=
  ⟨64,72, (if right then e.highExpLo else e.lowExpLo : ℕ)/(10^80:ℚ),
    (if right then e.highExpHi else e.lowExpHi : ℕ)/(10^80:ℚ)⟩

def LogEdge.enclosure (e : LogEdge) (right : Bool) : Interval :=
  let w := e.expProof right
  ⟨w.lower^64,w.upper^64⟩

def LogEdge.Valid (e : LogEdge) : Prop :=
  0 < e.x ∧ (e.expProof false).Valid e.low (e.enclosure false) ∧
  (e.expProof true).Valid e.high (e.enclosure true) ∧
  (e.enclosure false).hi ≤ (e.x:ℚ) ∧ (e.x:ℚ) ≤ (e.enclosure true).lo

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem log_edges_checked : ∀ k : Fin 6, (edge k).Valid := by
  unfold LogEdge.Valid ExpWitness.Valid
  decide +kernel

theorem log_edge (k : Fin 6) : ((edge k).low:ℝ) ≤ Real.log (edge k).x ∧ Real.log (edge k).x ≤ (edge k).high := by
  obtain ⟨pos,lo,hi,low,high⟩ := log_edges_checked k
  have e := Interval.log_sound (I:=⟨(edge k).x,(edge k).x⟩) (K:=⟨(edge k).low,(edge k).high⟩)
    (Interval.contains_point ((edge k).x:ℚ)) (by change (0:ℚ) < ((edge k).x:ℚ); exact_mod_cast pos) lo hi low high
  simpa only [Interval.Contains,Rat.cast_natCast] using e

def geoPiece (k : Fin 5) : Fin 33 := ⟨28+k.val,by omega⟩
def original (k : Fin 5) : GeoQ := ![geo28,geo29,geo30,geo31,geo32] k

/-- The five witness sizes are the numbers of cells in the published partition. -/
theorem recorded_cells (k : Fin 5) : cellNum (geoPiece k) = (original k).n := by
  have active : ∀ i : Fin 5, XCh < pieceStop (geoPiece i) := by decide +kernel
  rw [cellNum,ite_eq_left (active k),cellStart]
  fin_cases k
  · exact cellCount_28
  · exact cellCount_29
  · exact cellCount_30
  · exact cellCount_31
  · exact cellCount_32

def fine (k : Fin 5) : GeoQ :=
  let a := edge k.castSucc
  let b := edge k.succ
  ⟨(original k).n,a.low,a.high,b.low,b.high,0⟩

def peak (k : Fin 5) : ℕ := ![93,223,403,418,86] k

private theorem endpoints : ∀ k : Fin 5, (edge k.castSucc).x = max (pieceStart (geoPiece k)) XCh ∧
    (edge k.succ).x = pieceStop (geoPiece k) ∧ 0 < (original k).n := by decide +kernel

private theorem start_eq (k : Fin 5) : cellStart (geoPiece k) = ((edge k.castSucc).x:ℝ) := by
  rw [(endpoints k).1,cellStart,Nat.cast_max]

private theorem original_enclosed (k : Fin 5) :
    Encl (original k) (cellStart (geoPiece k)) (pieceStop (geoPiece k):ℝ) := by
  fin_cases k
  · exact encl_28
  · exact encl_29
  · exact encl_30
  · exact encl_31
  · exact encl_32

private theorem fine_cell_log (k : Fin 5) {j : ℕ} (hj : j ≤ (original k).n) :
    let z := cellPoint (cellStart (geoPiece k)) (pieceStop (geoPiece k):ℝ) (original k).n j
    ((fine k).Llo j:ℝ) ≤ Real.log z ∧ Real.log z ≤ ((fine k).Lhi j:ℝ) := by
  dsimp only
  rw [start_eq,←(endpoints k).2.1]
  have hx : (0:ℝ) < (edge k.castSucc).x := by exact_mod_cast (log_edges_checked k.castSucc).1
  have hy : (0:ℝ) < (edge k.succ).x := by exact_mod_cast (log_edges_checked k.succ).1
  have hn : (0:ℝ) < (original k).n := by exact_mod_cast (endpoints k).2.2
  rw [log_cellPoint hx hy]
  let t : ℝ := j/(original k).n
  have h0 : 0 ≤ t := div_nonneg (Nat.cast_nonneg _) hn.le
  have h1 : t ≤ 1 := (div_le_one hn).mpr (by exact_mod_cast hj)
  obtain ⟨a,b⟩ := log_edge k.castSucc
  obtain ⟨c,d⟩ := log_edge k.succ
  dsimp only [GeoQ.Llo,GeoQ.Lhi,fine]
  push_cast
  change _ + t*(_-_) ≤ _ + t*(_-_) ∧ _ + t*(_-_) ≤ _ + t*(_-_)
  constructor
  · nlinarith only [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr a),mul_nonneg h0 (sub_nonneg.mpr c)]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr b),mul_nonneg h0 (sub_nonneg.mpr d)]

noncomputable def cellLogCap (k : Fin 5) (j : ℕ) : ℝ := by
  classical
  exact (cellCard 570 (cellStart (geoPiece k)) (pieceStop (geoPiece k):ℝ) (original k).n j : ℝ) *
    Real.log (cellPoint (cellStart (geoPiece k)) (pieceStop (geoPiece k):ℝ) (original k).n (j+1))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem all_cells : ∀ k : Fin 5, ∀ j : Fin (original k).n,
    ((original k).m j:ℚ)*(fine k).Lhi (j+1) ≤ (data (geoPiece k)).logCap := by decide +kernel

private theorem peaks : ∀ k : Fin 5, peak k < (original k).n ∧
    (data (geoPiece k)).logCap - 1/(10^52:ℚ) < ((original k).m (peak k):ℚ)*(fine k).Llo (peak k+1) := by
  decide +kernel

/-- All 1,950 physical geometric cells lie under the archived cap. In each
piece a specified cell is within one unit in the 52nd decimal place. -/
theorem geometric_caps (k : Fin 5) :
    (∀ j < (original k).n, cellLogCap k j ≤ ((data (geoPiece k)).logCap:ℝ)) ∧
    peak k < (original k).n ∧ ((data (geoPiece k)).logCap:ℝ) - 1/10^52 < cellLogCap k (peak k) := by
  have eq (j : ℕ) (hj : j < (original k).n) := (original_enclosed k).card_eq hj
  constructor
  · intro j hj
    rw [cellLogCap,eq j hj]
    exact (mul_le_mul_of_nonneg_left (fine_cell_log k (Nat.succ_le_of_lt hj)).2 (Nat.cast_nonneg _)).trans
      (by exact_mod_cast all_cells k ⟨j,hj⟩)
  · obtain ⟨hp,low⟩ := peaks k
    refine ⟨hp,?_⟩
    rw [cellLogCap,eq _ hp]
    have realLow := (Rat.cast_lt (K := ℝ)).mpr low
    push_cast at realLow
    exact realLow.trans_le (mul_le_mul_of_nonneg_left (fine_cell_log k (Nat.succ_le_of_lt hp)).1 (Nat.cast_nonneg _))

end Sarkozy.RecordInduction.Selected.Restoration.Census
