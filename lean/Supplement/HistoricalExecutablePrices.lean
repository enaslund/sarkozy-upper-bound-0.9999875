module

public import Supplement.HistoricalExecutableProfiles
public import Supplement.SelectedUpperRootHistoricalHighData
public meta import Supplement.HistoricalExecutable

/-! The original 19 graded and five coarse bases, evaluated on the
histogram of the same accepted physical profiles. -/
@[expose] public section
namespace Sarkozy.F3Kernel.Executable
open Sarkozy.Supplement.PartitionData Sarkozy.Supplement.AnchorPrice

def groupProduct := executableBody% Sarkozy.Supplement.PartitionData.groupProduct [Nat.rec] [iterate]
theorem groupProduct_eq_spec : groupProduct = Sarkozy.Supplement.PartitionData.groupProduct := by
  delta groupProduct Sarkozy.Supplement.PartitionData.groupProduct
  rw [iterate_eq]

def numerator := executableBody% HistogramRow.numerator [Sarkozy.Supplement.PartitionData.groupProduct] [groupProduct]
theorem numerator_eq : numerator = HistogramRow.numerator := by
  delta numerator HistogramRow.numerator
  rw [groupProduct_eq_spec]

def bases (cut : Cut) : List Basis :=
  factors cut ++ List.ofFn (fun j : Fin 5 => (Sarkozy.HistoricalHigh.row cut j).basis)

def expanded (hist : List (HistogramRow × Nat)) : List HistogramRow :=
  hist.flatMap fun (r,n) => List.replicate n r

/-- Grouping equal leaves preserves every integer price, including the
parity and witness size. The multiplicity belongs to the complete profile. -/
theorem grouped_price (a : Basis) (hist : List (HistogramRow × Nat)) (k : Nat) (b : Bool) :
    ((expanded hist).map (fun r => r.contribution a.base k b)).sum =
      (hist.map fun (r,n) => if r.size=k ∧ decide (r.exponent%2=1)=b then n*numerator a.base r else 0).sum := by
  induction hist with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨r,n⟩ := p
    simp only [expanded,List.flatMap_cons,List.map_append,List.sum_append,List.map_replicate,
      List.map_cons,List.sum_cons,List.sum_replicate,smul_eq_mul]
    change _ + ((expanded ps).map _).sum = _ + _
    rw [ih]
    congr 1
    rw [numerator_eq,HistogramRow.contribution]
    split_ifs <;> simp

end Sarkozy.F3Kernel.Executable
