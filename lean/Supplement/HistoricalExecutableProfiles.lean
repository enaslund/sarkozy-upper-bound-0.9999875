module

public import Supplement.HistoricalExecutable
public import Supplement.PartitionDataProjection
public import Supplement.HistoricalSegments
public meta import Supplement.HistoricalExecutable

/-! An executable acceptance test for a word of the physical token machine.
Its successful result implies the same ordered transition and every projected
leaf profile in the historical segment proof. -/
@[expose] public section
namespace Sarkozy.F3Kernel.Executable

open Sarkozy.Supplement.PartitionData Sarkozy.HistoricalSegments

def sideIndices (G : Consts) (C wl k hw : ℕ) : ℕ → ℕ → ℕ → List FactorIndex
  | 0, _, _ => []
  | n+1, r, T =>
    if bit C (firstVertex r) then
      (true, signature T (firstVertex r)) ::
        sideIndices G C wl k hw n (Nat.shiftRight r 6) (T + adj64 G (firstVertex r))
    else integratedIndices G (n+1) r (witSwitch G k wl hw T).2

theorem sideIndices_eq : sideIndices = Sarkozy.Supplement.PartitionData.sideIndices := by
  funext G C wl k hw n r T
  induction n generalizing r T with
  | zero => rfl
  | succ n ih => simp only [sideIndices,Sarkozy.Supplement.PartitionData.sideIndices,ih,witSwitch_eq]

def sideExponent := executableBody% Sarkozy.Supplement.PartitionData.sideExponent [F3Kernel.witSwitch] [witSwitch]
theorem sideExponent_eq : sideExponent = Sarkozy.Supplement.PartitionData.sideExponent := by
  delta sideExponent Sarkozy.Supplement.PartitionData.sideExponent
  rw [witSwitch_eq]

def decodeProfile := executableBody% Sarkozy.Supplement.PartitionData.decodeProfile
  [F3Kernel.hSum,Sarkozy.Supplement.PartitionData.sideExponent,Sarkozy.Supplement.PartitionData.sideIndices]
  [hSum,sideExponent,sideIndices]

theorem decodeProfile_eq : decodeProfile = Sarkozy.Supplement.PartitionData.decodeProfile := by
  delta decodeProfile Sarkozy.Supplement.PartitionData.decodeProfile
  rw [hSum_eq,sideExponent_eq,sideIndices_eq]

/-- A split or class header consumes no profile. A leaf consumes one
entry whose witness size, exponent and multiset of insertion factors agree. -/
def consume (G : Consts) (s : St) (t : ℕ) (rows : List HistogramRow) : Option (List HistogramRow) :=
  if Nat.land t 3 = 2 then
    match s.cur, rows with
    | some c, x::xs =>
      let r := Nat.shiftRight t 2
      let k := Record.k r
      match decodeProfile G c r k with
      | some p => if profileKey (k,p) = profileKey x.expand then some xs else none
      | none => none
    | _,_ => none
  else some rows

private theorem consume_sound {G : Consts} {s next : St} {t : ℕ} {rows tail : List HistogramRow}
    (hstep : F3Kernel.step G s t = some next) (hc : consume G s t rows = some tail) :
    ((readLeafOutput G s t).toList.map fun o => profileKey (o.k,profile G o)) ++
      tail.map (fun r => profileKey r.expand) = rows.map (fun r => profileKey r.expand) := by
  by_cases ht : Nat.land t 3 = 2
  · obtain ⟨c,hs⟩ := step_current_of_tag (Or.inr ht) hstep
    obtain ⟨k,v,f,hv⟩ := step_leaf_check ht hs hstep
    obtain ⟨trace⟩ := leafCheck_trace hv
    have siz := trace.size
    subst k
    cases rows with
    | nil => simp only [consume,ite_eq_left ht,hs] at hc; cases hc
    | cons x xs =>
      unfold consume at hc
      simp only [ite_eq_left ht,hs,decodeProfile_eq] at hc
      cases hh : Sarkozy.Supplement.PartitionData.decodeProfile G c (Nat.shiftRight t 2) (Record.k (Nat.shiftRight t 2)) with
      | none => rw [hh] at hc; cases hc
      | some p =>
        rw [hh] at hc
        change (if profileKey (Record.k (Nat.shiftRight t 2),p) = profileKey x.expand then some xs else none) = some tail at hc
        by_cases eqn : profileKey (Record.k (Nat.shiftRight t 2),p) = profileKey x.expand
        · have htail : xs=tail := by simpa only [ite_eq_left eqn,Option.some.injEq] using hc
          subst tail
          rw [readLeafOutput_eq ht hs hv]
          simp only [Option.toList_some,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
            profile,hh,Option.getD_some,eqn]
        · rw [ite_eq_right eqn] at hc
          cases hc
  · have e : rows=tail := by simpa only [consume,ite_eq_right ht,Option.some.injEq] using hc
    subst tail
    simp only [readLeafOutput,ite_eq_right ht,Option.toList_none,List.map_nil,List.nil_append]

/-- Check a segment in order and reject both missing and unused profile entries. -/
def checkSegment (G : Consts) : List ℕ → St → List HistogramRow → Option St
  | [],s,rows => if rows.isEmpty then some s else none
  | t::ts,s,rows => do
      let next ← step G s t
      let tail ← consume G s t rows
      checkSegment G ts next tail

theorem checkSegment_sound {G : Consts} {ts : List ℕ} {s final : St} {rows : List HistogramRow}
    (h : checkSegment G ts s rows = some final) :
    Segment G profileKey s final ts ((rows.map HistogramRow.expand).map profileKey) := by
  induction ts generalizing s rows with
  | nil =>
    cases rows with
    | nil =>
      have : s=final := Option.some.inj h
      subst final
      exact ⟨rfl,rfl⟩
    | cons => cases h
  | cons t ts ih =>
    simp only [checkSegment,step_eq] at h
    cases hstep : F3Kernel.step G s t with
    | none => simp [hstep] at h
    | some next =>
      cases hc : consume G s t rows with
      | none => simp [hstep,hc] at h
      | some tail =>
        have sub := ih (by simpa [hstep,hc] using h : checkSegment G ts next tail = some final)
        refine ⟨by simpa [F3Kernel.run_cons,hstep] using sub.transition,?_⟩
        have rest := sub.values
        have parts := consume_sound hstep hc
        simp only [profilesAt,List.map_map,Function.comp_def] at rest ⊢
        simp only [leafOutputs,hstep,List.map_append,rest]
        exact parts

end Sarkozy.F3Kernel.Executable
