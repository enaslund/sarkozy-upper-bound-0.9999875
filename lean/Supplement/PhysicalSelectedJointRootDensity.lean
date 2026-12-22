module

public import Supplement.PhysicalSelectedJointRootChamber

/-! Absolute continuity of the actual middle root half law with respect to the
old fold half law, and the resulting finite pointwise restoration factor. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle

open Filter Finset Function Sarkozy.TheoremC Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor
  Sarkozy.MainAnchor Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.PartV Sarkozy.PaperFrame Sarkozy.DensityFibre
  Sarkozy.BlockSpecPaper Sarkozy.RecordInduction.BlockClosing Sarkozy.RecordInduction.Production
  Sarkozy.FourierArithmetic Sarkozy.Structured Sarkozy.Comparison Sarkozy.RecordExpansion Sarkozy.OpsVariance
  Sarkozy.Variance Sarkozy.TheoremCBlock Sarkozy.DensityUpgrade Sarkozy.FirstStagePaper Sarkozy.MiddleRecords
  Sarkozy.PartVRecords Sarkozy.FiveType Sarkozy.Labellings Sarkozy.MiddleComparison
open scoped Topology

private def liftVertex (j : Fin 2) (v : Fin 3 × Fin 2) : ZMod 6 × Fin 2 :=
  ((![![2,3,4],![3,2,1]] : Fin 2 → Fin 3 → ZMod 6) j v.1,v.2)

private theorem lift_inj : ∀ j, Function.Injective (liftVertex j) := by
  unfold Function.Injective
  decide +kernel

private theorem lift_edges : ∀ (j : Fin 2) (a b : Fin 3 × Fin 2),(a,b) ∈ (foldGraph (Fin 2)).E →
    (liftVertex j a,liftVertex j b) ∈ (recordGraph (Fin 2)).E := by
  simp only [mem_foldGraph,mem_recordGraph]
  decide +kernel

private theorem lift_reads : ∀ (j : Fin 2) (v : Slot),v ∈ (firstChamberCut (foldCutA j)).half →
    liftVertex j (midEmission (Labellings.fold (foldPat j)) v) = midEmission id v := by decide +kernel

private theorem restrict_fold {p : ℕ} [Fact p.Prime] (j : Fin 2) (y : ZMod 6 × Fin 2 → ZMod p)
    (hy : y ∈ injLabellings (ZMod p) (recordGraph (Fin 2))) :
    y ∘ liftVertex j ∈ injLabellings (ZMod p) (foldGraph (Fin 2)) := by
  rw [mem_injLabellings_iff_feasible] at hy ⊢
  exact ⟨fun a _ b _ e => lift_inj j (hy.1 _ (mem_univ _) _ (mem_univ _) e),
    fun ⟨a,b⟩ he _ _ => hy.2 _ (lift_edges j a b he) (mem_univ _) (mem_univ _)⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι] (pr : ι → ℕ) [∀ k,Fact (pr k).Prime] (hn : MiddleNonempty pr)

private theorem root_support (s : Root) (y : ZMod 6 × Fin 2 → PartV.BlockLabel pr) (hy : (s.law pr hn).weight y ≠ 0) :
    ∀ k,(fun v => y v k) ∈ injLabellings (ZMod (pr k)) (recordGraph (Fin 2)) := by
  cases s with
  | uniform => exact (blockGraphLaw_weight_ne_zero pr _ hn.L2 y).mp hy
  | individual u =>
    change (FiniteLaw.tensor (fun k => individualRoot (pr k) u (hn.L2 k))).weight y ≠ 0 at hy
    rw [PartV.tensor_weight,prod_ne_zero_iff] at hy
    exact fun k => (graphLaw_weight_ne_zero _ _ _).mp ((individualRoot_support _ _ _ _).mp (hy k (mem_univ _)))
  | coherent =>
    let hη : (0:ℚ)<1/100 := by norm_num
    change (FiniteLaw.tensor (fun k => coherentRoot (pr k) CoherentDictionary.dictionary39 (67/40) hη (hn.L2 k))).weight y ≠ 0 at hy
    rw [PartV.tensor_weight,prod_ne_zero_iff] at hy
    exact fun k => (graphLaw_weight_ne_zero _ _ _).mp ((coherentRoot_support _ _ _ hη _ _).mp (hy k (mem_univ _)))

noncomputable def rootHalfLaw (s : Root) (j : Fin 2) :
    FiniteLaw ((firstChamberCut (foldCutA j)).Half → PartV.BlockLabel pr) :=
  (s.law pr hn).map (fun y v => y (midEmission id v.val))

noncomputable def foldHalfLaw (j : Fin 2) :
    FiniteLaw ((firstChamberCut (foldCutA j)).Half → PartV.BlockLabel pr) :=
  (blockGraphLaw pr (foldGraph (Fin 2)) hn.F2).map (fun y v => y (midEmission (Labellings.fold (foldPat j)) v.val))

/-- Restriction of every charged native root labelling gives a charged fold
labelling with the same physical half configuration. -/
theorem physical_root_half_ac (s : Root) (j : Fin 2) (x) :
    (foldHalfLaw pr hn j).weight x = 0 → (rootHalfLaw pr hn s j).weight x = 0 := by
  contrapose!
  intro h
  obtain ⟨y,hy,rfl⟩ := (map_weight_ne_zero ..).mp h
  apply (map_weight_ne_zero ..).mpr
  refine ⟨y ∘ liftVertex j,(blockGraphLaw_weight_ne_zero pr _ hn.F2 _).mpr
    (fun k => restrict_fold j (fun v => y v k) (root_support pr hn s y hy k)),?_⟩
  funext v
  exact congrArg y (lift_reads j v.val v.property)

private theorem half_emit {V X : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    (c : ReflectionCut Slot) (μ : FiniteLaw (V → X)) (φ : Slot → V) :
    halfMarginalPlus c (signedIntegral (emit μ φ).weight) =
      (μ.map (fun y (v : c.Half) => y (φ v.val))).weight := by
  rw [UpperComparison.halfMarginalPlus_signedIntegral]
  funext x
  change (((μ.map (fun y => y ∘ φ)).map (fun z (v : c.Half) => z v.val)).weight x) = _
  rw [map_map']
  rfl

/-- The maximum of the actual finite half-law density, shared by the two
restoration inputs when their ratios coincide. -/
noncomputable def rootFoldMaximum (s : Root) (j : Fin 2) : ℝ :=
  univ.sup' univ_nonempty fun x => (rootHalfLaw pr hn s j).weight x/(foldHalfLaw pr hn j).weight x

theorem rootFoldMaximum_dominates (s : Root) (j : Fin 2) (x) :
    (rootHalfLaw pr hn s j).weight x ≤ rootFoldMaximum pr hn s j*(foldHalfLaw pr hn j).weight x := by
  by_cases h : (foldHalfLaw pr hn j).weight x=0
  · rw [physical_root_half_ac pr hn s j x h,h,mul_zero]
  · apply (div_le_iff₀ (lt_of_le_of_ne ((foldHalfLaw pr hn j).nonneg x) (Ne.symm h))).mp
    exact le_sup' (fun x => (rootHalfLaw pr hn s j).weight x/(foldHalfLaw pr hn j).weight x) (mem_univ x)

theorem one_le_rootFoldMaximum (s : Root) (j : Fin 2) : 1 ≤ rootFoldMaximum pr hn s j := by
  have h := sum_le_sum fun x (_ : x ∈ univ) => rootFoldMaximum_dominates pr hn s j x
  rwa [←mul_sum,(foldHalfLaw pr hn j).total,(rootHalfLaw pr hn s j).total,mul_one] at h

theorem oldRoot_half {b : Blk} (i : Fin 33) (hn : MiddleNonempty (primes b)) (j : Fin 2) :
    halfMarginalPlus (firstChamberCut (foldCutA j)) (oldRootMeasure i hn) = (rootHalfLaw (primes b) hn (root i) j).weight :=
  half_emit _ ((root i).law _ hn) (midEmission id)

theorem oldFold_half {b : Blk} (i : Fin 33) (hn : MiddleNonempty (primes b)) (j : Fin 2) :
    halfMarginalPlus (firstChamberCut (foldCutA j)) (oldFold b i hn j) = (foldHalfLaw (primes b) hn j).weight :=
  half_emit _ (blockGraphLaw (primes b) _ hn.F2) (midEmission (Labellings.fold (foldPat j)))

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A) {G : Refinement (U.toPrefix (hMR := hMR) (hFour := hFour) prices).toFamily}
  {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (I := (U.toPrefix (hMR := hMR) (hFour := hFour) prices).toFamily)
    (prefixOnly (I := U.toPrefix (hMR := hMR) (hFour := hFour) prices) G) d)

theorem physical_root_to_old_fold (L : ℕ) (B : Finset ℤ) (b : Blk) (i : Fin 33)
    (hn : MiddleNonempty (primes b)) (j : Fin 2) :
    let a : ScaleAtom L := .inl (.inr b)
    oneBlockEnergy H L B a (oldRootMeasure i hn) ≤
      rootFoldMaximum (primes b) hn (root i) j * oneBlockEnergy H L B a (oldFold b i hn j) := by
  apply physical_chamber_pointwise U H
  intro x
  rw [oldRoot_half,oldFold_half]
  exact rootFoldMaximum_dominates _ _ _ _ _

end Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle
