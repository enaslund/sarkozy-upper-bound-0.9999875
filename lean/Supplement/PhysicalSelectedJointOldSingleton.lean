module

public import Supplement.PhysicalSelectedJointClassGain
public import Supplement.PhysicalSelectedJointOneBlock

/-! Physical one-block pre-replacement energies and their fold or matching
orientation, at the selected joint comparison. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair

open Finset Function Sarkozy.TheoremC Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor
  Sarkozy.MainAnchor Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.PartV Sarkozy.PaperFrame Sarkozy.BlockSpecPaper
  Sarkozy.RecordInduction.BlockClosing Sarkozy.RecordInduction.Production Sarkozy.RecordExpansion Sarkozy.OpsVariance
  Sarkozy.Variance Sarkozy.FirstStagePaper Sarkozy.PartVRecords Sarkozy.SignedComponents Sarkozy.EnvelopeEnergiesPaper
  Sarkozy.MiddleRecords Sarkozy.TheoremCBlock ChosenMiddle

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A)

private theorem recFam_single {J X : Type} [Fintype J] [DecidableEq J] {V : J → Type}
    [∀ j,Fintype (V j)] [∀ j, DecidableEq (V j)] [Fintype X] [DecidableEq X] (c : ReflectionCut X)
    (O : ∀ j,((X → V j) → ℝ) →ₗ[ℝ] ℝ) (w : ∀ j,(X → V j) → ℝ) (m : ∀ j,(c.Half → V j) → ℝ) (a : J) :
    recFam c O {a} {a} w m=Function.update O a (signedIntegral (w a)) := by
  funext j
  by_cases hj : j=a
  · subst j; simp only [recFam,mem_singleton,ite_true,Function.update_self]
  · simp only [recFam,mem_singleton,hj,ite_false,Function.update_of_ne hj]

private theorem single_measure_energy {J : Type} [Fintype J] [DecidableEq J] {X : J → Type}
    [∀ j,Fintype (X j)] [∀ j,DecidableEq (X j)] (c : ReflectionCut Slot) (O : ∀ j,SlotMeasure (X j))
    (w : ∀ j,(Slot → X j) → ℝ) (m : ∀ j,(c.Half → X j) → ℝ) (a : J) (F : (∀ j,X j) → ℝ) :
    diagonalIntegral (tensorLaw (recFam c O {a} {a} w m)) F = insertionEnergy O a F (signedIntegral (w a)) := by
  rw [recFam_single]
  rfl

/-- An entry in a native variance pool belongs to a block site. -/
theorem native_variance_block (L : ℕ) (a : ScaleAtom L) :
    ∀ t ∈ (nativeVariancePool (hMR:=hMR) (hFour:=hFour) U L a).entries,
      ∃ b : Blk, a = .inl (.inr b) := by
  rcases a with ((q|b)|k)
  · exact fun t ht => (notMem_empty t ht).elim
  · exact fun _ _ => ⟨b,rfl⟩
  · exact fun t ht => (notMem_empty t ht).elim

variable {G : Refinement (U.toPrefix (hMR := hMR) (hFour := hFour) prices).toFamily}
  {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (I := (U.toPrefix (hMR := hMR) (hFour := hFour) prices).toFamily)
    (prefixOnly (I := U.toPrefix (hMR := hMR) (hFour := hFour) prices) G) d)

/-- The singleton word evaluates the actual selected old row, and that row
is one of the two physical folds or one of the two physical matchings. -/
theorem native_old_singleton_row (L : ℕ) (B : Finset ℤ) (ω : Choice ((productionData H).CL.T L))
    (hw : NativeVarianceWord (hMR:=hMR) (hFour:=hFour) U L ω) (a : ScaleAtom L)
    (hs : Choice.support ω={a}) :
    ∃ (b : Blk) (i : Fin 33),a=.inl (.inr b) ∧ blockSite b=.inl i ∧
      let m := nativeOldWeight U H L ω (.inl (.inr b))
      nativeOldEnergy U H L B (Choice.support ω) ω=oneBlockEnergy H L B (.inl (.inr b)) (signedIntegral m) ∧
      ((∃ j,m=oldFoldRow hW b j) ∨ (∃ j,m=oldMatchingRow hW b j)) := by
  obtain ⟨t,e,ht⟩ := exists_of_mem_support (D:=productionData H) ω (hs ▸ mem_singleton_self a)
  have hkey := hw a t e ht
  obtain ⟨b,rfl⟩ := native_variance_block (hMR:=hMR) (hFour:=hFour) U L a t hkey
  obtain ⟨⟨i,hm⟩,hrows⟩ := (physicalBlockVariancePool (hMR:=hMR) (hFour:=hFour) U L b).property t hkey
  refine ⟨b,i,rfl,hm,?_,?_⟩
  · rw [hs,nativeOldEnergy,single_measure_energy]
  · rw [nativeOldWeight,ht,Option.elim_some]
    exact hrows

/-- The reference background in a singleton native variance credit is exactly
the one used by the restoration of the same old fold or matching. -/
theorem native_old_singleton_energy (L : ℕ) (B : Finset ℤ) (ω : Choice ((productionData H).CL.T L))
    (hw : NativeVarianceWord (hMR:=hMR) (hFour:=hFour) U L ω) (a : ScaleAtom L)
    (hs : Choice.support ω={a}) :
    ∃ (b : Blk) (i : Fin 33),a=.inl (.inr b) ∧ blockSite b=.inl i ∧
      ∃ j : Fin 2,let hn := blockNonempty hW b
        let Y := oneBlockEnergy H L B (.inl (.inr b))
        nativeOldEnergy U H L B (Choice.support ω) ω=Y (oldFold b i hn j) ∨
        nativeOldEnergy U H L B (Choice.support ω) ω=Y (oldMatching b i hn j) := by
  obtain ⟨b,i,he,hm,hval,hrows⟩ := native_old_singleton_row U H L B ω hw a hs
  refine ⟨b,i,he,hm,?_⟩
  rcases hrows with ⟨j,hf⟩|⟨j,hf⟩
  · exact ⟨j,Or.inl (hval.trans (congrArg (fun K => oneBlockEnergy H L B (.inl (.inr b)) (signedIntegral K)) hf))⟩
  · exact ⟨j,Or.inr (hval.trans (congrArg (fun K => oneBlockEnergy H L B (.inl (.inr b)) (signedIntegral K)) hf))⟩

end Sarkozy.RecordInduction.Selected.Repair
