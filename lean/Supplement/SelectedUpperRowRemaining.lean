module

public import Supplement.SelectedUpperRowReservedFoldMatching

/-! The remaining physical upper rows after proving the reserved fold-field matching covariance. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows
open Finset Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.Labellings Sarkozy.BlockRows Sarkozy.UpperRecords
  Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.FiveType.TwoCoord Sarkozy.BlockInputs

def RemainingRows (k : Fin 310) : Prop :=
  ∀ (f : FieldTy), f≠.E → ∀ (p : ℕ) [Fact p.Prime], p%4=3 → (bandOf k).1≤p → p<(bandOf k).2 →
    WeilBound (ZMod p) → (2:ℝ)^20≤p → ∀ n : TailNonempty p,
    let W := tailFieldLaws p n
    let v := (entry k).prices
    let r := (√(p:ℝ))⁻¹
    let E := rowLaw1 W .E rfl f
    let F := rowLaw1 W .F rfl f
    PrimeForms true f (rowLaw2 W .E rfl f) (rowLaw2 W .F rfl f) r (v true (toFType f)) (bandOrd k f).h ∧
    (f=.L → PrimeForms false f E F r (v false (toFType f)) (bandRes k f).h) ∧
    (f=.F → ∀ b,(nuOf E).weight b≠0 →
      FormBound (nubOf E b) (foldCov (nubOf E b) (foldUnit E F b)) (((v false (toFType f)).cF:ℝ)*r) ∧
      JointBlockLower (nubOf E b) (matchCov (kernelOf E E b))
        (foldCov (nubOf E b) (foldUnit E F b)) (((v false (toFType f)).joint:ℝ)*r))

theorem RemainingRows.toPhysicalRows {k : Fin 310} (H : RemainingRows k) (four : Target.FourCycle) :
    PhysicalRows k := by
  apply PhysicalRowsOtherFields.toPhysicalRows _ four
  intro f he p _ h3 hp hi W h20 n
  obtain ⟨ho,hl,hf⟩ := H f he p h3 hp hi W h20 n
  refine ⟨ho,?_⟩
  cases f with
  | E => exact False.elim (he rfl)
  | L => exact hl rfl
  | F =>
    exact {
      mid := fun _ h=>by rcases h with h|h <;> cases h
      marL := fun h=>by rcases h with h|h <;> cases h
      fold := fun b hb=>(hf rfl b hb).1
      joint := fun _ b hb=>(hf rfl b hb).2
      matching := fun _ b hb=>ReservedFold.physical_matching k hp h3 W n b hb }

end Sarkozy.RecordInduction.UpperPrime.JointRows
