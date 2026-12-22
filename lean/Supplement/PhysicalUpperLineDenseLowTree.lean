module

public import Supplement.PhysicalUpperLineDenseHighNonstar
public import Supplement.SelectedUpperRectangleCount
public import Sarkozy.ExtractionK.TwoSided

/-! Binary certificates on an eighteen-site signed dense mask. Each leaf supplies
two occupied disjoint edges, an explicit cover and an integer square-root price. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low.Forest
open Finset Sarkozy.Extraction Sarkozy.ExtractionK Sarkozy.Labellings

abbrev Edge := I × I
inductive Tree
  | star
  | leaf (e f : Edge) (left right fee : ℕ)
  | fork (e : Edge) (absent present : Tree)

def Tree.price : Tree → ℕ
  | .star => 0
  | .leaf _ _ _ _ q => q
  | .fork _ l r => l.price+r.price

def sites (m : ℕ) : Finset I := univ.filter (fun i=>m.testBit i)
def checkWitness (M P A : Finset Edge) (w : Fin 2 → Edge) : Bool :=
  decide ((∀ i,w i∈P) ∧ (w 0).1≠(w 1).1 ∧ (w 0).2≠(w 1).2 ∧
    ∀ i j : Fin 2, ((w i).1,(w j).2)∈M → ((w i).1,(w j).2)∈P ∨ ((w i).1,(w j).2)∈A)

theorem witness_of_check {M P A : Finset Edge} {w : Fin 2 → Edge} (h : checkWitness M P A w=true) :
    IsWitness M P A w := by
  simp only [checkWitness,decide_eq_true_eq] at h
  obtain ⟨hm,hx,hy,hd⟩ := h
  refine ⟨hm,?_,?_,?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim (hx hij) | exact False.elim (hx hij.symm)
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim (hy hij) | exact False.elim (hy hij.symm)
  · rintro ⟨x,y⟩ he ⟨i,rfl⟩ ⟨j,rfl⟩
    exact hd i j he

def checkCover (M P A : Finset Edge) (w : Fin 2 → Edge) (Cx Cz : Finset I) : Bool :=
  decide ((∀ i,(w i).1∉Cx) ∧ (∀ i,(w i).2∉Cz) ∧
    ∀ e∈P∪(M\(P∪A)), ¬((∃ i,(w i).1=e.1)∧(∃ j,(w j).2=e.2)) → e.1∈Cx ∨ e.2∈Cz)

theorem cover_of_check {M P A : Finset Edge} {w : Fin 2 → Edge} {Cx Cz : Finset I}
    (h : checkCover M P A w Cx Cz=true) : IsCover M P A w Cx Cz := by
  simp only [checkCover,decide_eq_true_eq] at h
  exact ⟨h.1,h.2.1,h.2.2⟩

def fee (half Fr : Finset Edge) (V W Cx Cz : Finset I) : ℕ :=
  (Fr.filter (fun e=>e.1∈V)).card+(Fr.filter (fun e=>e.2∈W)).card+
    ((half.filter (fun e=>e.1∈V∧e.2∈V)).card+
    (half.filter (fun e=>e.1∈V∧e.2∈Cx ∨ e.1∈Cx∧e.2∈V)).card)+
    ((half.filter (fun e=>e.1∈W∧e.2∈W)).card+
    (half.filter (fun e=>e.1∈W∧e.2∈Cz ∨ e.1∈Cz∧e.2∈W)).card)

theorem fee_eq (G : OrientedGraph I) (Fr : Finset Edge) (V W Cx Cz : Finset I) :
    fee G.E Fr V W Cx Cz=cmpEx G Fr V W Cx Cz := rfl

def Tree.check (half M P A : Finset Edge) : Tree → Bool
  | .star => decide (¬IsNonstar (M \ A))
  | .leaf e f lx lz q =>
    let w := ![e,f]
    let x := sites lx
    let z := sites lz
    let E := fee half (M\(P∪A)) (witV w) (witW w) x z + 2*(if witnessIdx P w=univ then 1 else 0)
    checkWitness M P A w && checkCover M P A w x z && decide (2^E ≤ q^2)
  | .fork e l r => decide (e∈M \ (P∪A)) && l.check half M P (insert e A) && r.check half M (insert e P) A

end Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low.Forest
