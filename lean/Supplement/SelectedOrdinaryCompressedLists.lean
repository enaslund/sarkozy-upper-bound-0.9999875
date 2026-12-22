module
public import Supplement.SelectedOrdinaryCompressedTally
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Compressed
open Finset
def matching : Finset Edge := ⟨([(4,0),(5,0),(8,0),(9,0),(4,1),(5,1),(8,1),(9,1),(6,2),(7,2),(10,2),(11,2),(6,3),(7,3),(10,3),(11,3),(0,4),(1,4),(8,4),(9,4),(0,5),(1,5),(8,5),(9,5),(2,6),(3,6),(10,6),(11,6),(2,7),(3,7),(10,7),(11,7),(0,8),(1,8),(4,8),(5,8),(0,9),(1,9),(4,9),(5,9),(2,10),(3,10),(6,10),(7,10),(2,11),(3,11),(6,11),(7,11)] : List Edge), by decide +kernel⟩
def folded : Finset Edge := ⟨([(2,0),(3,0),(8,0),(9,0),(10,0),(11,0),(2,1),(3,1),(8,1),(9,1),(10,1),(11,1),(0,2),(1,2),(4,2),(5,2),(6,2),(7,2),(0,3),(1,3),(4,3),(5,3),(6,3),(7,3),(0,4),(1,4),(2,4),(3,4),(6,4),(7,4),(0,5),(1,5),(2,5),(3,5),(6,5),(7,5),(4,6),(5,6),(8,6),(9,6),(10,6),(11,6),(4,7),(5,7),(8,7),(9,7),(10,7),(11,7),(4,8),(5,8),(6,8),(7,8),(10,8),(11,8),(4,9),(5,9),(6,9),(7,9),(10,9),(11,9),(0,10),(1,10),(2,10),(3,10),(8,10),(9,10),(0,11),(1,11),(2,11),(3,11),(8,11),(9,11)] : List Edge), by decide +kernel⟩
def listed (d : Bool) : Finset Edge := if d then folded else matching
theorem lists : ∀d,physical d=listed d := by decide +kernel
def listedGroup (d : Bool) (e : Edge) := ∑b∈children (listed d) e,fee (listed d) (e,b)
theorem group_list (d : Bool) (e : Edge) : groupSum d e=listedGroup d e := by simp only [groupSum,listedGroup,lists]
end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Compressed
