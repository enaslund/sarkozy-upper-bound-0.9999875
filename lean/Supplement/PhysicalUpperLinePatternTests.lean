module

public import Supplement.PhysicalUpperLineRecordEmission

/-! Exact transfer of emitted tests between records of the same LR or RL
state. Each pattern reads the same twelve field sites, possibly listing a
site in different slots. -/
@[expose] public section

namespace Sarkozy.RecordInduction.UpperRepair.LinePattern

open Finset Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.HsumProof Sarkozy.UpperComparison
open Sarkozy.Labellings Sarkozy.ComparisonLawPaper Sarkozy.F7Repair Rename

/-- Field site read at an emitted slot. -/
def coordinate (s : Bool) (φ : pattern (LineSwap.state s)) (j : reservedCut.Half) :=
  ((LineSwap.state s).1.pat φ.1 j.val.1,(LineSwap.state s).2.pat φ.2 j.val.2.1)

private def slot (u v : Chamber) : reservedCut.Half := ⟨(u,v,0),by
  change (u,v,0) ∈ univ ×ˢ (univ ×ˢ ({0} : Finset (Fin 2)))
  simp⟩

theorem coordinate_cover (s : Bool) (φ ψ : pattern (LineSwap.state s)) (j : reservedCut.Half) :
    ∃ k : reservedCut.Half, coordinate s ψ k=coordinate s φ j := by
  obtain ⟨i,hi⟩ := (DenseMerge.chart s).surjective (coordinate s φ j)
  have h₁ := (DenseMerge.observed s φ i).2 ⟨j.val.1,j.val.2.1,hi⟩
  obtain ⟨u,v,h₂⟩ := (DenseMerge.observed s ψ i).1 h₁
  exact ⟨slot u v,h₂.symm.trans hi⟩

/-- Read an output for φ using one chosen occurrence of each of its sites in
ψ. The exact coordinate equality controls every test on the original laws. -/
noncomputable def reindex {X : Type*} (s : Bool) (φ ψ : pattern (LineSwap.state s))
    (z : reservedCut.Half → X) (j : reservedCut.Half) : X :=
  z (Classical.choose (coordinate_cover s φ ψ j))

theorem reindex_half {X : Type*} [Fintype X] [DecidableEq X] (s : Bool) (φ ψ : pattern (LineSwap.state s))
    (x : Sites (LineSwap.state s).1.field (LineSwap.state s).2.field → X) :
    reindex s φ ψ (upHalf ((LineSwap.state s).1.pat ψ.1) ((LineSwap.state s).2.pat ψ.2) x) =
      upHalf ((LineSwap.state s).1.pat φ.1) ((LineSwap.state s).2.pat φ.2) x := by
  funext j
  exact congrArg x (Classical.choose_spec (coordinate_cover s φ ψ j))

variable {ι : Type} [Fintype ι] [DecidableEq ι] (pr : ι → ℕ) [∀ i,Fact (pr i).Prime]
  (hn : UpperNonempty pr) (s : Bool) (φ ψ : pattern (LineSwap.state s))

theorem pull_reindex (f : halfTest pr) : pullTest pr ψ (f ∘ reindex s φ ψ)=pullTest pr φ f := by
  funext y
  exact congrArg f (reindex_half s φ ψ y)

theorem norm_reindex (f : halfTest pr) : observedNorm pr hn ψ (f ∘ reindex s φ ψ)=observedNorm pr hn φ f := by
  unfold observedNorm
  rw [pull_reindex]

theorem form_reindex (P : FiniteLaw (DenseMerge.FullSites s → BlockLabel pr)) (f g : halfTest pr) :
    observedForm pr hn ψ P (f ∘ reindex s φ ψ) (g ∘ reindex s φ ψ)=observedForm pr hn φ P f g := by
  unfold observedForm
  rw [pull_reindex,pull_reindex]

end Sarkozy.RecordInduction.UpperRepair.LinePattern
