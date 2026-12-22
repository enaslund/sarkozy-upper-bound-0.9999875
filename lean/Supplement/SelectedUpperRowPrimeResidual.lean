module

public import Supplement.SelectedUpperRowLargeMiddle

/-! Remaining upper row estimates. The middle-density comparison is
already proved above 2^176, including the remainder of the final band. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows
open Finset Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.Labellings Sarkozy.BlockRows Sarkozy.UpperRecords
  Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.FiveType.TwoCoord Sarkozy.BlockInputs

structure ResidualTests (ordinary : Bool) (p : ℕ) {X : Type} [Fintype X] [DecidableEq X]
    (E F : FiniteLaw (Fin 3→X)) (r : ℝ) (v : Row) (h : ℚ) : Prop where
  middle : p<2^176 → ∀ b,(nuOf E).weight b≠0 → Real.exp (-(v.ell:ℝ)) ≤ midDens E F b ∧ midDens E F b≤Real.exp v.ell
  marginal : ∀ b,(nuOf E).weight b≠0 → nrm (nubOf E b) (fun x=>kone (nubOf E b) (foldUnit E F b) x-1)≤(v.marginal:ℝ)*r
  fold : ∀ b,(nuOf E).weight b≠0 → FormBound (nubOf E b) (foldCov (nubOf E b) (foldUnit E F b)) ((v.cF:ℝ)*r)
  matching : ordinary=true → ∀ b,(nuOf E).weight b≠0 →
    FormBound (nubOf E b) (matchCov (kernelOf E E b)) (min (v.cE:ℝ) (h:ℝ)*r)
  joint : ∀ b,(nuOf E).weight b≠0 → JointBlockLower (nubOf E b) (matchCov (kernelOf E E b))
    (foldCov (nubOf E b) (foldUnit E F b)) ((v.joint:ℝ)*r)

def PrimeResidualRows (k : Fin 310) : Prop :=
  ∀ (f : FieldTy), f≠.E → ∀ (p : ℕ) [Fact p.Prime], p%4=3 → (bandOf k).1≤p → p<(bandOf k).2 →
    WeilBound (ZMod p) → (2:ℝ)^20≤p → ∀ n : TailNonempty p,
    let W := tailFieldLaws p n
    let v := (entry k).prices
    let r := (√(p:ℝ))⁻¹
    ResidualTests true p (rowLaw2 W .E rfl f) (rowLaw2 W .F rfl f) r (v true (toFType f)) (bandOrd k f).h ∧
    (f=.L → ResidualTests false p (rowLaw1 W .E rfl f) (rowLaw1 W .F rfl f) r (v false (toFType f)) (bandRes k f).h)

theorem PrimeResidualRows.toPhysicalRows {k : Fin 310} (H : PrimeResidualRows k) (four : Target.FourCycle) : PhysicalRows k := by
  apply LayerResidualRows.toPhysicalRows _ four
  intro f he p _ h3 lo hi W h20 n
  obtain ⟨o,l⟩ := H f he p h3 lo hi W h20 n
  constructor
  · exact {
      mid := fun _ _=>by
        rcases lt_or_ge p (2^176) with h|h
        · exact o.middle h
        · exact LargeMiddle.ordinary k f he h W h20 n
      marL := fun _=>o.marginal
      fold := o.fold
      joint := fun _=>o.joint
      matching := fun _=>o.matching rfl }
  · rintro rfl
    have h := l rfl
    exact {
      middle := by
        rcases lt_or_ge p (2^176) with u|u
        · exact h.middle u
        · exact LargeMiddle.reserved k u W h20 n
      marginal := h.marginal
      fold := h.fold
      joint := h.joint }

end Sarkozy.RecordInduction.UpperPrime.JointRows
