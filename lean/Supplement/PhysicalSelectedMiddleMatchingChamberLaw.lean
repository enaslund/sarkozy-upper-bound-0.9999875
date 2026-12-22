module

public import Supplement.PhysicalSelectedMiddleMatchingSignedPair

/-! Invariance of the actual emitted neutral matching half under all six
first-chamber slot permutations. The representatives chosen by chartRead are
used only on actual matching configurations. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.MatchingStar
open Finset Sarkozy.OpsFeature Sarkozy.PartV Sarkozy.BlockSpecPaper Sarkozy.CancellationSteps Sarkozy.MainAnchor
  Sarkozy.FirstStagePaper Sarkozy.Labellings MatchingPair
open scoped BigOperators

set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

def halfMove (k : Fin 6) (v : reservedCut.Half) : reservedCut.Half :=
  ⟨(chartSlot k v.1.1,v.1.2),by
    have h : ∀(k : Fin 6) (z : Slot), z∈reservedCut.half → (chartSlot k z.1,z.2)∈reservedCut.half := by decide +kernel
    exact h k v.1 v.2⟩

def move {b : Blk} (k : Fin 6) (x : Half b) : Half b := x ∘ halfMove k

def turn (b : Blk) (s : Bool) (k : Fin 6) (x : MatchingPair.Triple b) : MatchingPair.Triple b :=
  fun j=>(coord b (act s k 0) x j,coord b (act s k 1) x j,coord b (act s k 2) x j)

private theorem turn_coord (b : Blk) (s : Bool) (k : Fin 6) (i : Fin 3) (x : MatchingPair.Triple b) :
    coord b i (turn b s k x)=coord b (act s k i) x := by fin_cases i <;> rfl

private theorem turn_undo : ∀ (s : Bool) (k : Fin 6) (i : Fin 3),
    act s k (act s (reverseChamber k) i)=i ∧ act s (reverseChamber k) (act s k i)=i := by decide +kernel

private def turnEquiv (b : Blk) (s : Bool) (k : Fin 6) : MatchingPair.Triple b ≃ MatchingPair.Triple b where
  toFun := turn b s k
  invFun := turn b s (reverseChamber k)
  left_inv x := by
    funext j
    change (coord b _ (turn b s k x) j,coord b _ (turn b s k x) j,coord b _ (turn b s k x) j)=_
    simp only [turn_coord,(turn_undo s k _).1]
    rfl
  right_inv x := by
    funext j
    change (coord b _ (turn b s (reverseChamber k) x) j,coord b _ (turn b s (reverseChamber k) x) j,
      coord b _ (turn b s (reverseChamber k) x) j)=_
    simp only [turn_coord,(turn_undo s k _).2]
    rfl

private theorem turn_density (b : Blk) (s : Bool) (k : Fin 6) (x : MatchingPair.Triple b) :
    mEB (turn b s k x)=mEB x := by
  apply prod_congr rfl
  intro j _
  let z := x j
  let e (i : Fin 3) := ![z.1,z.2.1,z.2.2] i
  change (if e (act s k 0)≠e (act s k 1) ∧ e (act s k 0)≠e (act s k 2) ∧ e (act s k 1)≠e (act s k 2)
      then _ else (0:ℝ))=(if e 0≠e 1 ∧ e 0≠e 2 ∧ e 1≠e 2 then _ else _)
  have hi (f : Fin 3→ZMod (primes b j)) : (f 0≠f 1 ∧ f 0≠f 2 ∧ f 1≠f 2) ↔ Function.Injective f := by
    constructor
    · intro h i l hE
      fin_cases i <;> fin_cases l <;> grind
    · intro h
      exact ⟨fun h0=>absurd (h h0) (by decide),fun h0=>absurd (h h0) (by decide),fun h0=>absurd (h h0) (by decide)⟩
  have hI : Function.Injective (act s k) := fun a d h=>by
    simpa only [(turn_undo s k _).2] using congrArg (act s (reverseChamber k)) h
  have hE : Function.Injective (fun i=>e (act s k i)) ↔ Function.Injective e :=
    ⟨fun h a d h0=>by
       have h1:=h (a₁:=act s (reverseChamber k) a) (a₂:=act s (reverseChamber k) d)
       have hh:=congrArg (act s k) (h1 (by simpa only [(turn_undo s k _).1] using h0))
       simpa only [(turn_undo s k _).1] using hh,
     fun h=>h.comp hI⟩
  have hiff := (hi (fun i=>e (act s k i))).trans (hE.trans (hi e).symm)
  by_cases h : e 0≠e 1 ∧ e 0≠e 2 ∧ e 1≠e 2
  · rw [ite_eq_left (hiff.mpr h),ite_eq_left h]
  · rw [ite_eq_right (fun h0=>h (hiff.mp h0)),ite_eq_right h]

private theorem chart_value (b : Blk) (s : Bool) (x : MatchingPair.Triple b) (v : reservedCut.Half) :
    chartPlace b s x v=coord b (chartIndex s (Sarkozy.Labellings.matching (orientation s) v.1.1)) x := by
  cases s <;> unfold chartPlace place NormBoundsPaper3.hfE
  all_goals generalize Sarkozy.Labellings.matching _ v.1.1=i
  all_goals fin_cases i <;> rfl

theorem physical_turn (b : Blk) (s : Bool) (k : Fin 6) (x : MatchingPair.Triple b) :
    move k (chartPlace b s x)=chartPlace b s (turn b s k x) := by
  funext v
  change chartPlace b s x (halfMove k v)=_
  simp only [chart_value,turn_coord]
  exact congrArg (fun i=>coord b i x) (physical_chamber_action k s v.1.1)

theorem half_move (w : Target.Weil) (b : Blk) (s : Bool) (k : Fin 6) (F : Half b→ℝ) :
    halfE w b (orientation s) (fun x=>F (move k x))=halfE w b (orientation s) F := by
  simp only [chart_expectation,physical_turn,E]
  apply Fintype.sum_equiv (turnEquiv b s k)
  intro x
  change mEB x*_=mEB (turn b s k x)*_
  rw [turn_density]
  rfl

theorem read_move (b : Blk) (s : Bool) (k : Fin 6) (i : Fin 3) (x : MatchingPair.Triple b) :
    chartRead b s i (move k (chartPlace b s x))=chartRead b s (act s k i) (chartPlace b s x) := by
  simp only [physical_turn,chart_read_place,turn_coord]

theorem kernel_move (b : Blk) (s : Bool) (k : Fin 6) (x z : MatchingPair.Triple b) :
    chamberKernel b s k (move k (chartPlace b s x)) (move k (chartPlace b s z))=
      physicalKernel b s (chartPlace b s x) (chartPlace b s z) := by
  simp only [chamberKernel,physicalKernel,read_move,mark,(turn_undo s k _).1]

end Sarkozy.RecordInduction.Selected.Repair.MatchingStar
