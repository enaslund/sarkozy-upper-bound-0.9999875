module

public import Supplement.HistoricalExecutableForest
public import Std.Data.HashMap.Lemmas

/-! The histogram update in the archive reader counts each accepted profile
once. Expanding its hash table preserves the list of physical rows up to
permutation, independently of iteration order. -/
@[expose] public section
namespace Sarkozy.F3Kernel.Executable
open Sarkozy.Supplement.PartitionData Sarkozy.Supplement.AnchorPrice Sarkozy.HistoricalHigh Sarkozy.HistoricalForest Sarkozy.HistoricalAssembly Sarkozy.UpperCapsPaper

abbrev RowKey := Nat × Nat × Nat
abbrev ProfileCounts := Std.HashMap RowKey Nat

def rowKey (r : HistogramRow) : RowKey := (r.size,r.exponent,r.packed)
def keyRow (k : RowKey) : HistogramRow := ⟨k.1,k.2.1,k.2.2⟩

def recordKey (m : ProfileCounts) (k : RowKey) : ProfileCounts :=
  m.alter k (fun n => some (n.getD 0+1))

def collectKeys (ks : List RowKey) (m : ProfileCounts) := ks.foldl recordKey m

private theorem update_count (ks : List RowKey) (m : ProfileCounts) (k : RowKey) :
    ((collectKeys ks m)[k]?).getD 0 = (m[k]?).getD 0 + ks.count k := by
  induction ks generalizing m with
  | nil => simp [collectKeys]
  | cons x xs ih =>
    change ((collectKeys xs (recordKey m x))[k]?).getD 0 = _
    rw [ih]
    unfold recordKey
    by_cases h : x=k
    · subst x; simp [Nat.add_assoc,Nat.add_comm]
    · simp [Std.HashMap.getElem?_alter,h,List.count_cons_of_ne]

private def repeatKeys (rows : List (RowKey × Nat)) := rows.flatMap fun v => List.replicate v.2 v.1

private theorem absent_count (rows : List (RowKey × Nat)) (k : RowKey)
    (absent : ∀ v∈rows,v.1 ≠ k) : (repeatKeys rows).count k=0 := by
  induction rows with
  | nil => rfl
  | cons v vs ih =>
    simp only [repeatKeys,List.flatMap_cons,List.count_append,List.count_replicate]
    have sub := ih (fun y h => absent y (List.mem_cons_of_mem _ h))
    simp only [beq_eq_false_iff_ne.mpr (absent v List.mem_cons_self),Bool.false_eq_true,ite_false,Nat.zero_add]
    exact sub

private theorem present_count (rows : List (RowKey × Nat)) (k : RowKey) (n : Nat)
    (distinct : rows.Pairwise fun u v => (u.1 == v.1)=false) (present : (k,n)∈rows) :
    (repeatKeys rows).count k=n := by
  induction rows with
  | nil => cases present
  | cons v vs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp distinct
    simp only [repeatKeys,List.flatMap_cons,List.count_append,List.count_replicate]
    rcases List.mem_cons.mp present with same|member
    · subst v
      have sub := absent_count vs k fun y hy => Ne.symm (beq_eq_false_iff_ne.mp (head y hy))
      simp only [beq_self_eq_true,ite_true]
      rw [←repeatKeys,sub,Nat.add_zero]
    · have sub := ih tail member
      simp only [head _ member,Bool.false_eq_true,ite_false,Nat.zero_add]
      exact sub

private theorem count_entries (m : ProfileCounts) (k : RowKey) :
    (repeatKeys m.toList).count k = (m[k]?).getD 0 := by
  cases h : m[k]? with
  | none =>
    apply absent_count
    intro y hy eqn
    obtain ⟨v,n⟩ := y
    change v=k at eqn
    subst v
    have impossible := Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hy
    simp only [h,reduceCtorEq] at impossible
  | some n => exact present_count _ _ n m.distinct_keys_toList (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr h)

def countedHistogram (rows : List HistogramRow) : List (HistogramRow × Nat) :=
  (collectKeys (rows.map rowKey) {}).toList.map fun (k,n) => (keyRow k,n)

theorem counted_permutation (rows : List HistogramRow) :
    rows.Perm (expanded (countedHistogram rows)) := by
  let keys := rows.map rowKey
  let table := collectKeys keys {}
  have eqn : keys.Perm (repeatKeys table.toList) := by
    apply List.perm_iff_count.mpr
    intro k
    rw [count_entries,update_count]
    simp
  have back := eqn.map keyRow
  have inv : keys.map keyRow=rows := by simp [keys,List.map_map,Function.comp_def,rowKey,keyRow]
  rw [inv] at back
  simpa [repeatKeys,countedHistogram,table,keys,expanded,List.map_flatMap,List.flatMap_map,
    Function.comp_def] using back

/-- A closed archive batch has a physical span with all 144 prices on the rows
actually read by its hash table. No assumption on the printed histogram is needed. -/
theorem span_of_counted_batches (c : Cut) (lo : Nat) (xs : List Slice) (final : St)
    (pass : checkSlices (constants c) xs (startState lo)=some final)
    (closed : final.cur=none ∧ final.stack=[] ∧ final.cmass=final.lmass) :
    let hist := countedHistogram (xs.flatMap Slice.rows)
    Span c lo final.last final.cmass
      (fun j i b => histogramPrice hist (basisAt c j) (i.val+2) b)
      (fun j i b => histogramPrice hist (row c j).basis (i.val+2) b) :=
  span_of_batches c lo xs final _ pass closed (counted_permutation _)

end Sarkozy.F3Kernel.Executable
