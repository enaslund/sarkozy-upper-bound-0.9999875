module

public import Supplement.HistoricalNativeGrid

/-! A successful batch from the compiled archive reader supplies a physical
span whose 19 graded and five coarse rows are exactly its returned array.
The same token stream supplies the transition, the mass and all 144 prices. -/
@[expose] public section
namespace Sarkozy.F3Kernel.Executable.Archive
open Sarkozy.Supplement.AnchorPrice Sarkozy.HistoricalForest Sarkozy.HistoricalAssembly Sarkozy.HistoricalHigh

/-- A slice has the token and leaf lists flushed together by the reader. -/
structure ArchiveSlice where
  tokens : List Nat
  rows : List HistogramRow

def ArchiveSlice.physical (s : ArchiveSlice) : Executable.Slice :=
  ⟨s.tokens,s.rows.map HistogramRow.physical⟩

def checkArchive (G : Consts) : List ArchiveSlice → St → Option St
  | [],s => some s
  | x::xs,s => (checkSegment G x.tokens s x.rows).bind (checkArchive G xs)

theorem checkArchive_agrees (G : Consts) (xs : List ArchiveSlice) (s : St) :
    checkArchive G xs s = Executable.checkSlices G (xs.map ArchiveSlice.physical) s := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simp only [checkArchive,List.map_cons,Executable.checkSlices,ArchiveSlice.physical,check_agrees]
    exact congrArg _ (funext ih)

def archiveBases : Cut → List Basis | .ll20 => ll20Bases | .ll22 => ll22Bases

private theorem archiveBases_eq (c : Cut) : archiveBases c=(Executable.bases c).map ofBasis := by
  cases c
  · exact bases_agree.1
  · exact bases_agree.2

private theorem lowLength (c : Cut) : (factors c).length=19 := by cases c <;> rfl

private theorem fullLength (c : Cut) : (Executable.bases c).length=24 := by
  simp [Executable.bases,lowLength]

def readPrice (g : Grid) (j : Nat) (i : Fin 3) (b : Bool) : Nat :=
  ((g[j]?.bind fun r => r[2*i.val+b.toNat]?).getD 0)

private theorem validKeys (ks : List Executable.RowKey) (m : Executable.ProfileCounts)
    (hs : ∀ k∈ks,2≤k.1) (hm : ∀ k∈m,2≤k.1) :
    ∀ k∈Executable.collectKeys ks m,2≤k.1 := by
  induction ks generalizing m with
  | nil => exact hm
  | cons a ks ih =>
    apply ih _ (fun k hk => hs k (List.mem_cons_of_mem _ hk))
    intro k hk
    by_cases eqn : a=k
    · exact eqn ▸ hs a List.mem_cons_self
    · apply hm
      simpa [Executable.recordKey,Std.HashMap.mem_alter,eqn,Ne.symm eqn] using hk

def archiveKey (r : HistogramRow) : Executable.RowKey := (r.size,r.exponent,r.packed)

def archiveTable (xs : List ArchiveSlice) : Executable.ProfileCounts :=
  Executable.collectKeys ((xs.flatMap ArchiveSlice.rows).map archiveKey) {}

private theorem mappedRows (xs : List ArchiveSlice) :
    (xs.map ArchiveSlice.physical).flatMap Executable.Slice.rows=
      (xs.flatMap ArchiveSlice.rows).map HistogramRow.physical := by
  simp [List.flatMap_map,List.map_flatMap,ArchiveSlice.physical]

private theorem table_entries (xs : List ArchiveSlice) :
    physicalEntries (archiveTable xs) =
      Executable.countedHistogram ((xs.map ArchiveSlice.physical).flatMap Executable.Slice.rows) := by
  rw [mappedRows]
  simp only [physicalEntries,archiveTable,Executable.countedHistogram,List.map_map]
  rfl

private theorem table_sizes (xs : List ArchiveSlice)
    (sizes : ∀ x∈xs.flatMap ArchiveSlice.rows,2≤x.size) :
    ∀ v∈(archiveTable xs).toList,2≤v.1.1 := by
  intro v hv
  have member := Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hv
  have hm : v.1 ∈ Executable.collectKeys ((xs.flatMap ArchiveSlice.rows).map archiveKey) {} := Std.HashMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some member)
  apply validKeys ((xs.flatMap ArchiveSlice.rows).map archiveKey) {} _ _ v.1 hm
  · intro k hk
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hk
    exact sizes x hx
  · simp

private def Sized (rows : List HistogramRow) := ∀ r∈rows,2≤r.size

private theorem consume_sized (G : Consts) (s : St) (t : Nat) (rows tail : List HistogramRow)
    (pass : consume G s t rows = some tail) (valid : Sized tail) : Sized rows := by
  unfold consume at pass
  by_cases leaf : Nat.land t 3=2
  · rw [ite_eq_left leaf] at pass
    cases hc : s.cur with
    | none => rw [hc] at pass; cases pass
    | some c =>
      rw [hc] at pass
      cases rows with
      | nil => simp [Sized]
      | cons r rs =>
        let k := Record.k (Nat.shiftRight t 2)
        change (match decodeProfile G c (Nat.shiftRight t 2) k with
          | some p => if profileKey (k,p)=profileKey r.expand then some rs else none
          | none => none) = some tail at pass
        cases hd : decodeProfile G c (Nat.shiftRight t 2) k with
        | none => rw [hd] at pass; cases pass
        | some p =>
          rw [hd] at pass
          change (if profileKey (k,p)=profileKey r.expand then some rs else none)=some tail at pass
          split at pass
          · rename_i equal
            have hsize : k=r.size := congrArg Prod.fst equal
            cases pass
            intro x hx
            rcases List.mem_cons.mp hx with rfl|mem
            · rw [←hsize]
              exact Nat.le_add_left _ _
            · exact valid x mem
          · cases pass
  · rw [ite_eq_right leaf] at pass
    exact (Option.some.inj pass) ▸ valid

private theorem segment_sized (G : Consts) (ts : List Nat) (s final : St) (rows : List HistogramRow)
    (pass : checkSegment G ts s rows=some final) : Sized rows := by
  induction ts generalizing s rows with
  | nil => cases rows with
           | nil => simp [Sized]
           | cons r rs => simp [checkSegment] at pass
  | cons t ts ih =>
    cases st : step G s t with
    | none => simp [checkSegment,st] at pass
    | some m =>
      cases hc : consume G s t rows with
      | none => simp [checkSegment,st,hc] at pass
      | some tail =>
        exact consume_sized G s t rows tail hc (ih m tail (by simpa [checkSegment,st,hc] using pass))

private theorem archive_sized (G : Consts) (xs : List ArchiveSlice) (s final : St)
    (pass : checkArchive G xs s=some final) : Sized (xs.flatMap ArchiveSlice.rows) := by
  induction xs generalizing s with
  | nil => simp [Sized]
  | cons a xs ih =>
    cases h : checkSegment G a.tokens s a.rows with
    | none => simp [checkArchive,h] at pass
    | some m =>
      have tail := ih m (by simpa [checkArchive,h] using pass)
      intro x hx
      rcases List.mem_append.mp (List.flatMap_cons ▸ hx) with front|rest
      · exact segment_sized G a.tokens s m a.rows h x front
      · exact tail x rest

/-- The reader tests the size when it parses a leaf, checks all transitions
at its slice boundaries, then tests closure and equality of the root and leaf
masses. These checks recover the span at the actual 24 by six grid. -/
theorem span_of_archive (c : Cut) (lo : Nat) (xs : List ArchiveSlice) (final : St)
    (pass : checkArchive (constants c) xs (startState lo)=some final)
    (closed : final.cur=none ∧ final.stack=[] ∧ final.cmass=final.lmass) :
    let grid := gridTotals (archiveBases c) (archiveTable xs)
    Span c lo final.last final.cmass
      (fun j i b => readPrice grid j.val i b)
      (fun j i b => readPrice grid (19+j.val) i b) := by
  have sizes := archive_sized _ xs _ final pass
  rw [checkArchive_agrees] at pass
  have span := Executable.span_of_counted_batches c lo _ final pass closed
  let fs := Executable.bases c
  have atIndex (j : Fin fs.length) (i : Fin 3) (b : Bool) :
      readPrice (gridTotals (archiveBases c) (archiveTable xs)) j.val i b =
        Executable.histogramPrice (Executable.countedHistogram ((xs.map ArchiveSlice.physical).flatMap Executable.Slice.rows))
          fs[j.val] (i.val+2) b := by
    unfold readPrice
    rw [archiveBases_eq,grid_price _ _ j i b (table_sizes xs sizes),table_entries]
    rfl
  have len : fs.length=24 := fullLength c
  have low (j : Fin 19) : j.val<(factors c).length := (lowLength c).symm ▸ j.isLt
  have eqLow (j : Fin 19) (i : Fin 3) (b : Bool) := atIndex ⟨j.val,by omega⟩ i b
  have eqHigh (j : Fin 5) (i : Fin 3) (b : Bool) := atIndex ⟨19+j.val,by omega⟩ i b
  have lowBasis (j : Fin 19) : fs[j.val]'(by omega)=basisAt c j := by
    simp [fs,Executable.bases,List.getElem_append_left (low j),basisAt,List.getD_eq_getElem?_getD,low j]
  have highBasis (j : Fin 5) : fs[19+j.val]'(by omega)=(Sarkozy.HistoricalHigh.row c j).basis := by
    simp [fs,Executable.bases,List.getElem_append_right,lowLength]
    fin_cases j <;> rfl
  have l := funext fun (j : Fin 19) => funext fun (i : Fin 3) => funext fun (b : Bool) => (eqLow j i b).trans (by rw [lowBasis])
  have h := funext fun (j : Fin 5) => funext fun (i : Fin 3) => funext fun (b : Bool) => (eqHigh j i b).trans (by rw [highBasis])
  change Span _ _ _ _ _ _
  rw [l,h]
  exact span

end Sarkozy.F3Kernel.Executable.Archive
