module

public import Supplement.SelectedUpperRowOrdinaryLayerWeights

/-! At a given field value only the twins of one even object and one odd object can occur. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Joint
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.JointRows Sarkozy.JointRows.StarOps

def active (e o : Fin 3) : Finset I := univ.filter fun i=>group i=2*e.val ∨ group i=2*o.val+1

theorem choose_cell (x : I→ℝ) (hx : ∀i j,¬overlap i j → x i*x j=0) :
    ∃e o,∀i,i∉active e o → x i=0 := by
  classical
  have one (a : Fin 2) : ∃g : Fin 3,∀i,group i%2=a.val → x i≠0 → group i=2*g.val+a.val := by
    by_cases yes : ∃i,group i%2=a.val ∧ x i≠0
    · obtain ⟨i,ia,nz⟩ := yes
      have small : group i<6 := by unfold group;omega
      refine ⟨⟨group i/2,by omega⟩,?_⟩
      intro j ja z
      have ov : overlap i j := by
        by_contra n
        exact (mul_ne_zero nz z) (hx i j n)
      change group j = 2 * (group i / 2) + a.val
      rcases ov with eq|distinct
      · omega
      · omega
    · exact ⟨0,fun i ia z=>False.elim (yes ⟨i,ia,z⟩)⟩
  obtain ⟨e,he⟩:=one 0
  obtain ⟨o,ho⟩:=one 1
  refine ⟨e,o,?_⟩
  intro i ni
  by_contra nz
  apply ni
  simp only [active,mem_filter,mem_univ,true_and]
  by_cases parity : group i%2=0
  · exact Or.inl (by simpa using he i parity nz)
  · exact Or.inr (ho i (by change group i%2=1;omega) nz)

/-- Two feature families inherit the same cell when they both vanish off one physical weight. -/
theorem common_of_sites {Y : Type*} (w u v : I→Y→ℝ)
    (disj : ∀t i j,¬overlap i j → w i t*w j t=0)
    (vanish : ∀t i,w i t=0 → u i t=0 ∧ v i t=0) :
    ∀t,∃e o,∀i,i∉active e o → u i t=0 ∧ v i t=0 := by
  intro t
  obtain ⟨e,o,h⟩:=choose_cell (fun i=>w i t) (disj t)
  exact ⟨e,o,fun i n=>vanish t i (h i n)⟩

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Joint
