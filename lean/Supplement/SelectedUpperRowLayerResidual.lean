module

public import Supplement.SelectedUpperRowLayerCyclePhysical

/-! Remaining row tests at the endpoint. Matching covariance for the
reserved layer factor has been discharged for every physical middle pin. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows
open Finset Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.Labellings Sarkozy.BlockRows Sarkozy.UpperRecords
  Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.FiveType.TwoCoord Sarkozy.BlockInputs

structure LayerTests {X : Type} [Fintype X] [DecidableEq X] (E F : FiniteLaw (Fin 3→X)) (r : ℝ) (v : Row) : Prop where
  middle : ∀ b,(nuOf E).weight b≠0 → Real.exp (-(v.ell:ℝ)) ≤ midDens E F b ∧ midDens E F b≤Real.exp v.ell
  marginal : ∀ b,(nuOf E).weight b≠0 → nrm (nubOf E b) (fun x=>kone (nubOf E b) (foldUnit E F b) x-1)≤(v.marginal:ℝ)*r
  fold : ∀ b,(nuOf E).weight b≠0 → FormBound (nubOf E b) (foldCov (nubOf E b) (foldUnit E F b)) ((v.cF:ℝ)*r)
  joint : ∀ b,(nuOf E).weight b≠0 → JointBlockLower (nubOf E b) (matchCov (kernelOf E E b))
    (foldCov (nubOf E b) (foldUnit E F b)) ((v.joint:ℝ)*r)

def LayerResidualRows (k : Fin 310) : Prop :=
  ∀ (f : FieldTy), f≠.E → ∀ (p : ℕ) [Fact p.Prime], p%4=3 → (bandOf k).1≤p → p<(bandOf k).2 →
    WeilBound (ZMod p) → (2:ℝ)^20≤p → ∀ n : TailNonempty p,
    let W := tailFieldLaws p n
    let v := (entry k).prices
    let r := (√(p:ℝ))⁻¹
    PrimeForms true f (rowLaw2 W .E rfl f) (rowLaw2 W .F rfl f) r (v true (toFType f)) (bandOrd k f).h ∧
    (f=.L → LayerTests (rowLaw1 W .E rfl f) (rowLaw1 W .F rfl f) r (v false (toFType f)))

theorem LayerResidualRows.toPhysicalRows {k : Fin 310} (H : LayerResidualRows k) (four : Target.FourCycle) : PhysicalRows k := by
  apply ThreeRows.toPhysicalRows _ four
  intro f he p _ h3 lo hi W h20 n
  obtain ⟨o,l⟩ := H f he p h3 lo hi W h20 n
  refine ⟨o,?_⟩
  rintro rfl
  have h := l rfl
  exact {
    mid := fun _ _=>h.middle
    marL := fun _=>h.marginal
    fold := h.fold
    joint := fun _=>h.joint
    matching := fun _=>LayerCycles.selected_matching k lo h3 W n }

end Sarkozy.RecordInduction.UpperPrime.JointRows
