module

public import Supplement.HistoricalNativeBases
public import Supplement.HistoricalExecutableForest

/-! The standalone native reader implements the same accepted physical
transition, the same ordered leaf profiles and the same integer prices
as the mathematical checker for both archived graphs. -/
@[expose] public section
namespace Sarkozy.F3Kernel.Executable.Archive


def Profile.physical (p : Profile) : Sarkozy.Supplement.PartitionData.Profile := ⟨p.exponent,p.indices⟩

def HistogramRow.physical (r : HistogramRow) : Sarkozy.Supplement.PartitionData.HistogramRow := ⟨r.size,r.exponent,r.packed⟩

private theorem integrated_eq (G : Consts) : integratedIndices G = Sarkozy.Supplement.PartitionData.integratedIndices G := by
  funext n r T
  induction n generalizing r T with
  | zero => rfl
  | succ n ih => simp only [integratedIndices,Sarkozy.Supplement.PartitionData.integratedIndices,ih]; rfl

private theorem side_eq (G : Consts) (C wl k hw : Nat) :
    sideIndices G C wl k hw = Executable.sideIndices G C wl k hw := by
  funext n r T
  induction n generalizing r T with
  | zero => rfl
  | succ n ih =>
    simp only [sideIndices,Executable.sideIndices,ih,integrated_eq]
    rfl

private theorem packed_eq : packedList=F3Kernel.packedList := by
  funext n r
  induction n generalizing r with
  | zero => rfl
  | succ n ih => simp only [packedList,F3Kernel.packedList,ih]

private theorem exp_eq : sideExponent = Executable.sideExponent := by
  unfold sideExponent Executable.sideExponent
  rw [packed_eq]
  rfl

private theorem map_bind {α β γ : Type} (f : β → γ) (u : Option α) (v : α → Option β) :
    (u.bind v).map f = u.bind (fun x => (v x).map f) := by cases u <;> rfl

private theorem decoded_eq (G : Consts) (c : Cyl) (r k : Nat) :
    (decodeProfile G c r k).map Profile.physical = Executable.decodeProfile G c r k := by
  unfold decodeProfile Executable.decodeProfile
  simp only [side_eq,exp_eq,bind, map_bind]
  rfl

private theorem bags_eq : bagCode=Sarkozy.Supplement.PartitionData.bagCode := by
  funext ns
  induction ns with
  | nil => rfl
  | cons n ns ih => simp only [bagCode,Sarkozy.Supplement.PartitionData.bagCode,ih]

private theorem keys_eq (p : Profile) (k : Nat) :
    profileKey (k,p)=Sarkozy.Supplement.PartitionData.profileKey (k,p.physical) := by
  unfold profileKey Sarkozy.Supplement.PartitionData.profileKey indexBag Sarkozy.Supplement.PartitionData.indexBag
  rw [bags_eq]
  rfl

private theorem groups_eq : unpackGroups=Sarkozy.Supplement.PartitionData.unpackGroups := by
  funext n r
  induction n generalizing r with
  | zero => rfl
  | succ n ih => simp only [unpackGroups,Sarkozy.Supplement.PartitionData.unpackGroups,ih]

private theorem row_key_eq (r : HistogramRow) :
    profileKey r.expand=Sarkozy.Supplement.PartitionData.profileKey r.physical.expand := by
  unfold HistogramRow.expand
  rw [keys_eq]
  unfold HistogramRow.groups Sarkozy.Supplement.PartitionData.HistogramRow.expand
    Sarkozy.Supplement.PartitionData.HistogramRow.groups
  rw [groups_eq]
  rfl

theorem consume_agrees (G : Consts) (s : St) (t : Nat) (rows : List HistogramRow) :
    (consume G s t rows).map (List.map HistogramRow.physical) =
      Executable.consume G s t (rows.map HistogramRow.physical) := by
  unfold consume Executable.consume
  by_cases ht : Nat.land t 3=2
  · rw [ite_eq_left ht,ite_eq_left ht]
    cases hc : s.cur with
    | none => rfl
    | some c =>
      cases rows with
      | nil => rfl
      | cons x xs =>
        let r := Nat.shiftRight t 2
        let k := Record.k r
        change (match decodeProfile G c r k with
          | some p => if profileKey (k,p) = profileKey x.expand then some xs else none
          | none => none).map _ =
          (match Executable.decodeProfile G c r k with
          | some p => if Sarkozy.Supplement.PartitionData.profileKey (k,p) =
                Sarkozy.Supplement.PartitionData.profileKey x.physical.expand then some (xs.map HistogramRow.physical) else none
          | none => none)
        rw [←decoded_eq]
        cases hp : decodeProfile G c r k with
        | none => rfl
        | some p =>
          simp only [Option.map_some]
          rw [keys_eq,row_key_eq]
          split <;> rfl
  · rw [ite_eq_right ht,ite_eq_right ht]; rfl

theorem check_agrees (G : Consts) (ts : List Nat) (s : St) (rs : List HistogramRow) :
    checkSegment G ts s rs = Executable.checkSegment G ts s (rs.map HistogramRow.physical) := by
  induction ts generalizing s rs with
  | nil => cases rs <;> rfl
  | cons t ts ih =>
    simp only [checkSegment,Executable.checkSegment]
    cases h : Executable.step G s t with
    | none => rfl
    | some mid =>
      rw [←consume_agrees]
      cases h : consume G s t rs with
      | none => rfl
      | some next => exact ih mid next

theorem numerator_agrees (a : Basis) (r : HistogramRow) :
    r.numerator a.base = Executable.numerator a.base r.physical := rfl

def ofBasis (b : Sarkozy.Supplement.AnchorPrice.Basis) : Basis := ⟨b.ordinary,b.covered⟩

theorem base_agrees (b : Sarkozy.Supplement.AnchorPrice.Basis) : (ofBasis b).base=b.base := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem bases_agree :
    ll20Bases = (Executable.bases .ll20).map ofBasis ∧ ll22Bases = (Executable.bases .ll22).map ofBasis := by
  decide +kernel

end Sarkozy.F3Kernel.Executable.Archive
