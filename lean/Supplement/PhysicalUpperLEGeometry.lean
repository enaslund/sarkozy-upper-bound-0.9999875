module

public import Supplement.PhysicalUpperRecordsMixture

/-! The cross-incidence matrix and the six queries for the line × edge
records of §26. Each projection has three distinct edges and adds one. -/

@[expose] public section

namespace Sarkozy.RecordInduction.UpperRepair.LE
open Finset Sarkozy.PartV Sarkozy.Labellings Sarkozy.PartVRecords

abbrev state : PType × PType := (.L,.R)
abbrev Obj := ZMod 6 × Fin 3
abbrev Pattern := Fin 2 × Fin 3

def source (φ : Pattern) (j : Chamber) : Obj := (0, PType.R.pat φ j)
def target (φ : Pattern) (j : Chamber) : Obj := (2, PType.R.pat φ (chamberRotation j))

def required (φ : Pattern) : Finset (Obj × Obj) :=
  univ.image (fun j => (source φ j,target φ j))

def oldEdge (a b : Obj) : Bool :=
  twoLayerEdge typeL typeE (a.1,a.2,(0 : Fin 2)) (b.1,b.2,1)

theorem projected_geometry : ∀ φ : Pattern, (required φ).card = 3 ∧
    ((required φ).filter fun ab => !oldEdge ab.1 ab.2).card = 1 ∧
    ∀ ab ∈ required φ, oldEdge ab.2 ab.1 = false := by
  decide +kernel

/-- A half has 18 labels. The numbering only changes the coordinate notation
in the dense kernel and is used for both its half laws and its matrix. -/
theorem card_obj : Fintype.card Obj = 18 := by decide

noncomputable def chart : Obj ≃ Fin 18 := Fintype.equivFinOfCardEq card_obj

noncomputable def matrix (i j : Fin 18) : ℝ :=
  if oldEdge (chart.symm i) (chart.symm j) then 1
  else if oldEdge (chart.symm j) (chart.symm i) then -1 else 0

noncomputable def edges (φ : Pattern) : Finset (Fin 18 × Fin 18) :=
  (required φ).image (fun ab => (chart ab.1,chart ab.2))

theorem mem_edges (φ : Pattern) (j : Chamber) : (chart (source φ j),chart (target φ j)) ∈ edges φ :=
  mem_image.mpr ⟨_, mem_image.mpr ⟨j,mem_univ _,rfl⟩, rfl⟩

def beta : Fin 4 → ℚ := ![0,1/5,2/5,1]

theorem beta_range : ∀ j, 0 ≤ beta j ∧ beta j ≤ 1 := by decide +kernel

noncomputable def softened (φ : Pattern) (j : Fin 4) : Fin 18 → Fin 18 → ℝ :=
  soften matrix (edges φ) (beta j:ℝ) 1

theorem softened_range (φ : Pattern) (j : Fin 4) (a b : Fin 18) :
    -1 ≤ softened φ j a b ∧ softened φ j a b ≤ 1 := by
  apply soften_mem_Icc _ _ (by exact_mod_cast beta_range j) (by norm_num) _ a b
  intro i k
  unfold matrix
  split_ifs <;> norm_num

end Sarkozy.RecordInduction.UpperRepair.LE
