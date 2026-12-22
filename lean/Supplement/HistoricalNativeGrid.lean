module

public import Supplement.HistoricalNativeAgreement
public import Supplement.HistoricalNativeTotals
public import Supplement.HistoricalExecutableHistogram
public import Std.Data.HashMap.Lemmas

/-! Verify one cell of the compiled reader's two-dimensional accumulator
on an arbitrary histogram. The inner loop visits each anchor once and
keeps witness size and parity as separate indices. -/
@[expose] public section
namespace Sarkozy.F3Kernel.Executable.Archive

private def cell (grid : Grid) (j i : Nat) : Option Nat := grid[j]?.bind (fun r => r[i]?)

private theorem cell_bump (fs : Array Basis) (v : Entry) (grid : Grid) (a j i : Nat) :
    cell (bump fs v grid a) j i = if a=j ∧ bucket v.1=i
      then (cell grid j i).map (·+charge fs[j]! v) else cell grid j i := by
  by_cases hj : a=j
  · subst a
    cases hr : grid[j]? with
    | none => simp [cell,bump,Array.getElem?_modify,hr]
    | some r =>
      by_cases hi : bucket v.1=i <;> simp [cell,bump,Array.getElem?_modify,hr,hi]
  · simp [cell,bump,Array.getElem?_modify,hj]

def cellCharge (fs : Array Basis) (v : Entry) (j i : Nat) :=
  if bucket v.1=i then charge fs[j]! v else 0

private theorem loop_cell (fs : Array Basis) (v : Entry) (js : List Nat) (grid : Grid) (j i m : Nat)
    (value : cell grid j i=some m) :
    cell (js.foldl (bump fs v) grid) j i=some (m+js.count j*cellCharge fs v j i) := by
  induction js generalizing grid m with
  | nil => simpa using value
  | cons a as ih =>
    change cell (as.foldl _ (bump fs v grid a)) j i=_
    by_cases hj : a=j
    · subst a
      by_cases hb : bucket v.1=i
      · have step : cell (bump fs v grid j) j i=some (m+charge fs[j]! v) := by simp [cell_bump,hb,value]
        rw [ih _ _ step]
        simp only [List.count_cons_self,cellCharge,ite_eq_left hb,Nat.add_mul,Nat.one_mul]
        congr 1
        ac_rfl
      · have step : cell (bump fs v grid j) j i=some m := by simp [cell_bump,hb,value]
        rw [ih _ _ step]
        simp [cellCharge,hb]
    · have step : cell (bump fs v grid a) j i=some m := by simp [cell_bump,hj,value]
      simpa only [List.count_cons_of_ne hj] using ih _ _ step

private theorem anchors_cell (fs : Array Basis) (v : Entry) (grid : Grid) (j i m : Nat)
    (hj : j<fs.size) (value : cell grid j i=some m) :
    cell (addAnchors fs grid v) j i=some (m+cellCharge fs v j i) := by
  have h := loop_cell fs v (List.range fs.size) grid j i m value
  simpa [addAnchors,List.count_range,hj] using h

private theorem entries_cell (fs : Array Basis) (entries : List Entry) (grid : Grid) (j i m : Nat)
    (hj : j<fs.size) (value : cell grid j i=some m) :
    cell (entries.foldl (addAnchors fs) grid) j i=
      some (m+(entries.map (fun v => cellCharge fs v j i)).sum) := by
  induction entries generalizing grid m with
  | nil => simpa using value
  | cons v vs ih =>
    exact (ih _ _ (anchors_cell fs v grid j i m hj value)).trans (by simp [Nat.add_assoc])

theorem grid_cell (fs : List Basis) (h : Executable.ProfileCounts) (j i : Nat) (hj : j<fs.length) (hi : i<6) :
    ((gridTotals fs h)[j]?.bind fun r => r[i]?)=some ((h.toList.map (fun v => cellCharge fs.toArray v j i)).sum) := by
  have init : cell (Array.replicate fs.length (Array.replicate 6 0)) j i=some 0 := by
    simp [cell,hj,hi]
  simpa only [gridTotals,cell,Nat.zero_add] using entries_cell fs.toArray h.toList _ j i 0 (by simpa using hj) init

def physicalEntries (h : Executable.ProfileCounts) :=
  h.toList.map fun v => (Executable.keyRow v.1,v.2)

private theorem valid_bucket (k e packed : Nat) (hk : 2≤k) (i : Fin 3) (b : Bool) :
    bucket (k,e,packed)=2*i.val+b.toNat ↔ k=i.val+2 ∧ decide (e%2=1)=b := by
  cases b <;> simp only [bucket,Bool.toNat_false,Bool.toNat_true,decide_eq_false_iff_not,decide_eq_true_eq] <;> omega

/-- Each returned cell is the mathematical price of the same counted physical
profiles. The token reader accepts only witness sizes 2, 3 or 4. -/
theorem grid_price (fs : List Sarkozy.Supplement.AnchorPrice.Basis) (h : Executable.ProfileCounts)
    (j : Fin fs.length) (i : Fin 3) (b : Bool) (sizes : ∀ v∈h.toList,2≤v.1.1) :
    ((gridTotals (fs.map ofBasis) h)[j.val]?.bind fun r => r[2*i.val+b.toNat]?)=
      some (Executable.histogramPrice (physicalEntries h) fs[j.val] (i.val+2) b) := by
  have hj : j.val<(fs.map ofBasis).length := by simp
  have hi : 2*i.val+b.toNat<6 := by cases b <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega
  rw [grid_cell _ _ _ _ hj hi]
  congr 1
  unfold Executable.histogramPrice physicalEntries
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro v hv
  obtain ⟨⟨k,e,packed⟩,n⟩ := v
  have sz := sizes _ hv
  have basis : (fs.map ofBasis).toArray[j.val]! = ofBasis fs[j.val] := by
    simp [getElem!_pos]
  have eqn := valid_bucket k e packed sz i b
  simp only [cellCharge,charge,basis,Function.comp_apply,Executable.keyRow,eqn]
  split
  · rename_i h
    rw [numerator_agrees,base_agrees]
    rfl
  · rfl

end Sarkozy.F3Kernel.Executable.Archive
