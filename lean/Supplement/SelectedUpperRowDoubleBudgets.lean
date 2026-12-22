module

public import Supplement.SelectedUpperRowDoubleBudget0
public import Supplement.SelectedUpperRowDoubleBudget1
public import Supplement.SelectedUpperRowDoubleBudget2
public import Supplement.SelectedUpperRowDoubleBudget3
public import Supplement.SelectedUpperRowDoubleBudget4
public import Supplement.SelectedUpperRowDoubleBudget5

/-! The 450 ordinary classes and their nonstar allocation. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.DoubleE.Classes
open Finset

private def table (e : Edge) : ℕ :=
  match e.1.val, e.2.val with
  | 0, 2 => 310350
  | 0, 3 => 125600
  | 0, 4 => 48565
  | 1, 2 => 162090
  | 1, 3 => 66130
  | 1, 4 => 27490
  | 2, 0 => 590190
  | 2, 1 => 289330
  | 2, 4 => 15660
  | 3, 0 => 374800
  | 3, 1 => 192390
  | 3, 4 => 8830
  | 4, 0 => 250445
  | 4, 1 => 134920
  | 4, 2 => 60300
  | 4, 3 => 24735
  | 5, 0 => 160410
  | 5, 1 => 88450
  | 5, 2 => 40395
  | 5, 3 => 17490
  | _, _ => 0

theorem allocated_budget : (∑ R∈candidates, budget R) ≤ 2988570 := by
  have h (t : Finset Edge) : (∑ R∈t.biUnion lists, budget R) ≤ ∑ e∈t, ∑ R∈lists e, budget R := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert e t he ih =>
      rw [biUnion_insert,sum_insert he]
      have hs := Finset.sum_union_inter (s₁:=lists e) (s₂:=t.biUnion lists) (f:=budget)
      omega
  apply (h E).trans
  have hT : ∀ e∈E, (∑ R∈lists e, budget R)=table e := by
    rintro ⟨i,j⟩ he
    fin_cases i <;> fin_cases j
    · exact False.elim ((by decide : (0,0)∉E) he)
    · exact False.elim ((by decide : (0,1)∉E) he)
    · exact sum_02
    · exact sum_03
    · exact sum_04
    · exact sum_05
    · exact False.elim ((by decide : (1,0)∉E) he)
    · exact False.elim ((by decide : (1,1)∉E) he)
    · exact sum_12
    · exact sum_13
    · exact sum_14
    · exact sum_15
    · exact sum_20
    · exact sum_21
    · exact False.elim ((by decide : (2,2)∉E) he)
    · exact False.elim ((by decide : (2,3)∉E) he)
    · exact sum_24
    · exact sum_25
    · exact sum_30
    · exact sum_31
    · exact False.elim ((by decide : (3,2)∉E) he)
    · exact False.elim ((by decide : (3,3)∉E) he)
    · exact sum_34
    · exact sum_35
    · exact sum_40
    · exact sum_41
    · exact sum_42
    · exact sum_43
    · exact False.elim ((by decide : (4,4)∉E) he)
    · exact False.elim ((by decide : (4,5)∉E) he)
    · exact sum_50
    · exact sum_51
    · exact sum_52
    · exact sum_53
    · exact False.elim ((by decide : (5,4)∉E) he)
    · exact False.elim ((by decide : (5,5)∉E) he)
  rw [sum_congr rfl hT]
  decide +kernel

end Sarkozy.RecordInduction.UpperPrime.JointRows.DoubleE.Classes
