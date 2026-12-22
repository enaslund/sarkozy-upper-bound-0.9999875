module

public import Supplement.PhysicalSelectedJointOrientationLaws
public import Supplement.PhysicalSelectedJointMatchingWords

/-! Actual resident matching tags at the level of a selected atom. Only the
tag with the specified emitted orientation can realize its law. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair

open Finset Function Sarkozy.TheoremC Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor
  Sarkozy.MainAnchor Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.PartV Sarkozy.BlockSpecPaper
  Sarkozy.RecordInduction.BlockClosing Sarkozy.RecordInduction.Production Sarkozy.Structured Sarkozy.Comparison
  Sarkozy.RecordExpansion Sarkozy.RecordExpansion.Choice Sarkozy.OpsVariance Sarkozy.Variance
  Sarkozy.FirstStagePaper Sarkozy.TheoremCBlock Sarkozy.PartVRecords ChosenMiddle

set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 1024
set_option maxRecDepth 8192

structure MatchingSiteTags {X T : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    {Δ : T → SlotMeasure X} {D : T → ChangeType → SlotMeasure X}
    (P : NativeVariancePool Δ D) (πt : T → ChangeType → ℝ) (M F : Fin 2 → SlotMeasure X) where
  tag : Fin 2 → T
  mem : ∀ j,tag j∈P.entries
  law : ∀ j,signedIntegral (P.weight (tag j))=M j
  unique : ∀ t∈P.entries,∀ j,signedIntegral (P.weight t)=M j → t=tag j
  injective : Injective M
  separate : ∀ j k,M j≠F k
  cap : ∀ j k,P.cap (tag j)=P.cap (tag k)
  price : ∀ j k e,πt (tag j) e=πt (tag k) e

private theorem density_inj {Ω : Type} [Fintype Ω] [DecidableEq Ω] {x y : Ω → ℝ}
    (h : signedIntegral x=signedIntegral y) : x=y := by
  funext z
  simpa only [lawDensity_signedIntegral_eq] using congrFun (congrArg lawDensity h) z

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A) {G : Refinement (U.toPrefix (hMR := hMR) (hFour := hFour) prices).toFamily}
  {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (I := (U.toPrefix (hMR := hMR) (hFour := hFour) prices).toFamily)
    (prefixOnly (I := U.toPrefix (hMR := hMR) (hFour := hFour) prices) G) d)

/-- These two tags exhaust both emitted matching orientations on each selected middle site. -/
theorem matchingSiteTags_nonempty (L : ℕ) {X : Finset (ScaleAtom L)} (hm : MiddleSupport X)
    {a : ScaleAtom L} (ha : a∈X) :
    Nonempty (MatchingSiteTags (nativeVariancePool (hMR:=hMR) (hFour:=hFour) U L a) ((productionData H).CL.πt L a)
      (fun j => middleProductMatching hW L j false a) (fun j => middleProductFold hW L j a)) := by
  classical
  obtain ⟨b,i,rfl,hs⟩ := hm a ha
  simp only [middleProductMatching,middleProductFold,hs,Bool.false_eq_true,ite_false]
  obtain ⟨s⟩ := (orientedBlockVariancePool (hMR:=hMR) (hFour:=hFour) U L b).property.2 i hs
  refine ⟨⟨s.tag,s.mem,fun j => congrArg signedIntegral (s.weight j),?_,?_,?_,
    fun j k => (s.cap j).trans (s.cap k).symm,s.price⟩⟩
  · intro t ht j hj
    have hj' : _=oldMatchingRow hW b j := density_inj hj
    rcases s.complete t ht with ⟨k,hk⟩|⟨k,rfl⟩
    · exact False.elim (oldMatchingRow_ne_fold hW b j k (hj'.symm.trans hk))
    · exact congrArg s.tag (oldMatchingRow_injective hW b ((s.weight k).symm.trans hj'))
  · intro j k he
    exact oldMatchingRow_injective hW b (density_inj he)
  · intro j k he
    exact oldMatchingRow_ne_fold hW b j k (density_inj he)

end Sarkozy.RecordInduction.Selected.Repair
