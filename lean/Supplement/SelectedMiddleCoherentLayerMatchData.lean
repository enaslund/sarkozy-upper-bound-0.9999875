module

public import Supplement.SelectedMiddleCoherentLayerTriangleSupports

/-! A three-edge triangular matching for every choice of two disjoint physical
edges and every retained trace. The diagonal uses only the two chosen edges
and the score coordinate. The forbidden lower triangle excludes every possible
layer edge, so every intervening edge mask uses the same witness. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.CoherentLayer.Matching
open Finset Sarkozy.PartV.CoherentDictionary

def codeEdge : Fin 12→Fin 6 × Fin 6 :=
  ![(0,2),(0,4),(1,3),(1,5),(2,0),(2,4),(3,1),(3,5),(4,0),(4,2),(5,1),(5,3)]

def fullEdge (i j : Fin 6) : Bool := decide (i≠j ∧ i.val%2=j.val%2)
theorem full_edge_indices : ∀ i j, fullEdge i j=true ↔ ∃ e,codeEdge e=(i,j) := by decide +kernel

def halfFeature (right : Bool) (S : Support) (i : Fin 6) : Bool :=
  decide ((((i.val : ℕ) : ZMod 6),if right then (1:Fin 2) else 0)∈S)

theorem halfFeature_size : ∀ sc∈dictionary39, ∀ b : Bool, 3≤(univ.filter (fun i => halfFeature b sc.1 i=true)).card := by decide +kernel

def aug {I J : Type*} (E : I→J→Bool) (L : I→Bool) : I→Option J→Bool :=
  fun i j=>j.elim (L i) (E i)

def transpose {I : Type*} (b : Bool) (E : I→I→Bool) : I→I→Bool :=
  if b then (fun i j=>E j i) else E

def pickedEdges (e f : Fin 12) (i j : Fin 6) : Bool := decide ((i,j)=codeEdge e ∨ (i,j)=codeEdge f)

abbrev Choice := Fin 72
def reverseSide (w : Choice) : Bool := decide (36≤w.val)
def third (w : Choice) : Fin 6 := ⟨(w.val/6)%6,Nat.mod_lt _ (by decide)⟩
def perm (w : Choice) : Fin 3→Fin 3 :=
  (![![0,1,2],![0,2,1],![1,0,2],![1,2,0],![2,0,1],![2,1,0]] : Fin 6→Fin 3→Fin 3)
    ⟨w.val%6,Nat.mod_lt _ (by decide)⟩
def ends (w : Choice) (e : Fin 12) : Fin 6 × Fin 6 :=
  if reverseSide w then (codeEdge e).swap else codeEdge e

def left (w : Choice) (e f : Fin 12) (a : Fin 3) : Fin 6 := ![(ends w e).1,(ends w f).1,third w] (perm w a)
def right (w : Choice) (e f : Fin 12) (a : Fin 3) : Option (Fin 6) := ![some (ends w e).2,some (ends w f).2,none] (perm w a)

def valid (S : Support) (e f : Fin 12) (w : Choice) : Prop :=
  let l := left w e f
  let r := right w e f
  let b := reverseSide w
  Function.Injective l ∧ Function.Injective r ∧
    (∀ a,aug (transpose b (pickedEdges e f)) (halfFeature b S) (l a) (r a)=true) ∧
    ∀ a c,aug (transpose b fullEdge) (halfFeature b S) (l a) (r c)=true → a≤c

instance (S : Support) (e f : Fin 12) (w : Choice) : Decidable (valid S e f w) := by
  unfold valid Function.Injective;dsimp only;infer_instance

/-- Each entry contains at most four candidate matchings. The following kernel
check decides which choices work directly on the 39 original supports. -/
private def options : Fin 12→Fin 12→List Choice := ![
  ![[],[],[12,18,42],[12,36,42],[6,18,30],[6,18,30],[6,12,36],[12,36,7,43],[8,20,32],[],[6,12,36],[12,18,7,27]],
  ![[],[],[18,24,15,31],[24,30,36],[8,20,32],[],[6,36,31,51],[24,30,36],[6,18,30],[6,18,30],[6,36,66],[18,24,66]],
  ![[12,18,42],[18,24,13,33],[],[],[0,42,48],[18,24,48],[0,12,24],[0,12,24],[0,42,13,49],[12,18,42],[2,14,26],[]],
  ![[12,36,42],[24,30,36],[],[],[0,30,42],[24,30,1,21],[2,14,26],[],[0,30,42],[12,42,1,37],[0,12,24],[0,12,24]],
  ![[6,18,30],[6,18,30],[0,42,48],[0,30,42],[],[],[0,6,48],[0,30,7,27],[],[8,20,32],[0,6,48],[0,48,7,43]],
  ![[8,20,32],[],[18,24,48],[24,30,3,19],[],[],[6,48,54],[24,30,54],[6,18,30],[6,18,30],[6,48,19,39],[18,24,48]],
  ![[6,12,36],[6,36,33,49],[0,12,24],[0,12,24],[0,6,48],[6,48,54],[],[],[0,6,13,33],[6,12,54],[],[2,14,26]],
  ![[12,36,9,45],[24,30,36],[2,14,26],[],[0,30,9,25],[24,30,54],[],[],[0,30,60],[12,54,60],[0,12,24],[0,12,24]],
  ![[6,18,30],[6,18,30],[0,42,15,51],[0,30,42],[],[8,20,32],[0,6,15,31],[0,30,60],[],[],[0,6,66],[0,60,66]],
  ![[],[8,20,32],[12,18,42],[12,42,3,39],[6,18,30],[6,18,30],[6,12,54],[12,54,60],[],[],[6,12,3,19],[12,18,60]],
  ![[6,12,36],[6,36,66],[0,12,24],[0,12,24],[0,6,48],[6,48,21,37],[],[2,14,26],[0,6,66],[6,12,1,21],[],[]],
  ![[12,18,9,25],[18,24,66],[],[2,14,26],[0,48,9,45],[18,24,48],[0,12,24],[0,12,24],[0,60,66],[12,18,60],[],[]]]

private def rowCovered (e : Fin 12) : Prop :=
  ∀ f : Fin 12, (codeEdge e).1≠(codeEdge f).1 → (codeEdge e).2≠(codeEdge f).2 →
    ∀ sc∈dictionary39, (options e f).any (fun w=>decide (valid sc.1 e f w))=true

private instance (e : Fin 12) : Decidable (rowCovered e) := by unfold rowCovered; infer_instance

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
private theorem complete : ∀ e : Fin 12,rowCovered e := by
  intro e;fin_cases e <;> decide +kernel

theorem find_matching (S : Support × ℚ) (mem : S∈dictionary39) (e f : Fin 12)
    (hl : (codeEdge e).1≠(codeEdge f).1) (hr : (codeEdge e).2≠(codeEdge f).2) : ∃ w,valid S.1 e f w := by
  obtain ⟨w,_,hw⟩ := List.any_eq_true.mp (complete e f hl hr S mem)
  exact ⟨w,of_decide_eq_true hw⟩

end Sarkozy.RecordInduction.MiddleRoot.CoherentLayer.Matching
