module

public import Supplement.PhysicalUpperSoftNineCollisionGeometry
public import Supplement.SelectedUpperRectangleCount

/-! A binary partition of the physical soft-mask subsets. Forks decide one
free edge. A terminal star has no nonstar extension. Each other terminal
node carries the two forced edges and its integer price in hundredths. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Grouped
open Finset Sarkozy.Extraction Sarkozy.ExtractionK

abbrev Edge := I × I

inductive Tree
  | star
  | leaf (e f : Edge) (price : ℕ)
  | fork (e : Edge) (absent present : Tree)

def Tree.price : Tree → ℕ
  | .star => 0
  | .leaf _ _ q => q
  | .fork _ l r => l.price+r.price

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

def exposure (k : Fin 3) (M P A : Finset Edge) (w : Fin 2 → Edge) : ℕ :=
  cmpEx (halfGraph k) (M \ (P∪A)) (witV w) (witW w) (univ \ witV w) (univ \ witW w) +
  2*(if witnessIdx P w=univ then 1 else 0)

def weight (D : Coeff) (P : Finset Edge) : ℚ := ∏ e ∈ P,D e.1 e.2

def Tree.check (k : Fin 3) (D : Coeff) (M P A : Finset Edge) : Tree → Bool
  | .star => decide (¬IsNonstar (M \ A))
  | .leaf e f q =>
    let w := ![e,f]
    checkWitness M P A w && decide (10000*(weight D P)^2*(2:ℚ)^(exposure k M P A w)≤(q:ℚ)^2)
  | .fork e l r => decide (e∈M \ (P∪A)) && l.check k D M P (insert e A) && r.check k D M (insert e P) A

end Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Grouped
