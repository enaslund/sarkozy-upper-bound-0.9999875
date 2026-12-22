module

public import Supplement.SelectedMiddleCoherentModulation

/-! The 39 signed supports have just 15 distinct right-hand characters.
After collecting each right character, the 15 left coefficients have
squared norm at most 59 before their common factor 1/15. This includes
zero character values at queried field labels. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent.Expansion.CharacterColumns
open Finset Sarkozy.PositiveRoots.CoherentFrame Sarkozy.PartV.CoherentDictionary

abbrev HalfSupport := Finset (Fin 6)

def columns : List (HalfSupport × List (HalfSupport × ℤ)) :=
  [({2,4,5},[({0,1,2,3},-1),({0,1,3},-1)]),
   ({2,3,4,5},[({0,1,2,3},1),({0,1,2},1),({0,1,3},1),({0,2,3},1),({1,2,3},1)]),
   ({3,4,5},[({0,1,2,3},-1),({0,1,2},-1)]),
   ({2,3,4},[({0,1,2,3},-1),({1,2,3},-1)]),
   ({2,3,5},[({0,1,2,3},-1),({0,2,3},-1)]),
   ({0,4,5},[({0,1,4,5},-1),({0,1,5},-1)]),
   ({0,1,4,5},[({0,1,4,5},1),({0,1,4},1),({0,1,5},1),({0,4,5},-1),({1,4,5},-1)]),
   ({1,4,5},[({0,1,4,5},-1),({0,1,4},-1)]),
   ({0,1,4},[({0,1,4,5},1),({1,4,5},-1)]),
   ({0,1,5},[({0,1,4,5},1),({0,4,5},-1)]),
   ({0,2,3},[({2,3,4,5},1),({2,3,5},-1)]),
   ({0,1,2,3},[({2,3,4,5},1),({2,3,4},-1),({2,3,5},-1),({2,4,5},-1),({3,4,5},-1)]),
   ({1,2,3},[({2,3,4,5},1),({2,3,4},-1)]),
   ({0,1,2},[({2,3,4,5},1),({3,4,5},-1)]),
   ({0,1,3},[({2,3,4,5},1),({2,4,5},-1)])]

theorem column_count : columns.length=15 := by decide +kernel

theorem physical_supports :
    (dictionary39.map (fun sc => (chamberSupport true sc.1,chamberSupport false sc.1,sc.2))).Perm
      (columns.flatMap (fun c => c.2.map (fun s => (s.1,c.1,(s.2:ℚ)/15)))) := by decide +kernel

def signValue (t : Fin 3) : ℤ := (t.val:ℤ)-1

def intCoefficient (a : Fin 6→Fin 3) (terms : List (HalfSupport×ℤ)) : ℤ :=
  (terms.map (fun s => s.2*∏ i∈s.1,signValue (a i))).sum

private def squareTotal (a : Fin 6→Fin 3) : ℤ := (columns.map (fun c => intCoefficient a c.2 ^ 2)).sum

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem total_finite : ∀ a b c d e f : Fin 3, squareTotal ![a,b,c,d,e,f] ≤ 59 := by
  intro a b
  fin_cases a <;> fin_cases b <;> decide +kernel

theorem column_squares (a : Fin 6→Fin 3) : (columns.map (fun c => intCoefficient a c.2 ^ 2)).sum ≤ 59 := by
  have e : ![a 0,a 1,a 2,a 3,a 4,a 5]=a := by funext i; fin_cases i <;> rfl
  have h := total_finite (a 0) (a 1) (a 2) (a 3) (a 4) (a 5)
  rwa [e] at h

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent.Expansion.CharacterColumns
