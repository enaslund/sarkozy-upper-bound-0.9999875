module
public import Supplement.PhysicalUpperLineDenseLowSigned
public import Supplement.PhysicalUpperLineDenseHighEmission
import all Supplement.PhysicalUpperLineDenseHighEmission

/-! The low-range RL comparison on the actual signed emitted matrices. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low
open Finset Matrix Sarkozy.Labellings Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.PartVRecords Sarkozy.Cuts
open Sarkozy.SpectralC Sarkozy.SpectralD.StarMatrix Sarkozy.Recentering Sarkozy.UpperComparison
open Sarkozy.F7Repair UpperPrime.EL.Observed EmittedTensor
variable {p : ℕ} [Fact p.Prime]
open High Sarkozy.Extraction WeakExtraction
theorem emitted_change (hp : P3≤p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (hn : (injLabellings (ZMod p) (G (isRL 2))).Nonempty) (hn₂ : (injLabellings (ZMod p) (fullGraph (isRL 2))).Nonempty)
    (D : ComponentEstimates 2 hp h3 w hn hn₂)
    (certificate : ∀ a u v, |High.form (halfLaw hn) (nonstar (component 2 a)) u v|≤
      (2007000/(p:ℝ))*nrm (halfLaw hn) u*nrm (halfLaw hn) v)
    (φ : pattern (LineSwap.state (isRL 2))) (changed : upperFate (ordinary _ φ)=.changed)
    (f g : Output p → ℝ) (sk : Bool) :
    let O := (graphLaw _ hn₂).map (read φ)
    let Q := (densePrimeLayer 2 hp h3 w hn hn₂ D φ changed).law.map (read φ)
    |NormBoundsPaper2.chg1 (Nine.Strict.matrixOf Q) (Nine.Strict.matrixOf O) (1/2) (if sk then -(1/2) else 1/2)
      (if sk then 0 else 1) f g| ≤ rp p*((cap 2 false sk:ℝ)-(rebate 2 sk:ℝ)+9/40)*nrm (margX O) f*nrm (margX O) g := by
  let s := isRL 2
  let Q := correctedMixture 2 hp h3 w hn hn₂ D
  let O := oldPair hn₂
  let e := output (p:=p) s φ
  have obs (u : Output p → ℝ) : Observable observedSites (fun x=>((u ∘ e) x:ℂ)) :=
    emittedTest_observable s φ (fun y=>(u y:ℂ))
  have price := Low.physical_signed hp h3 w hn hn₂ D certificate (f ∘ e) (g ∘ e) (obs f) (obs g) sk
  have old := transpose_old h3 hn hn₂ (f ∘ e) (g ∘ e)
  dsimp only
  rw [marginal_emit,High.nrm_map,High.nrm_map]
  change |NormBoundsPaper2.chg1 (Nine.Strict.matrixOf ((Q.map (readPair s)).map (read φ))) _ _ _ _ f g|≤_
  rw [←restore hn₂]
  simp only [NormBoundsPaper2.chg1,matrix_emit]
  apply Eq.trans_le (congrArg (fun x : ℝ=>|x|) ?_) price
  dsimp only
  change _=signed sk (paired Q (f ∘ e) (g ∘ e)-paired O (f ∘ e) (g ∘ e))
    (paired Q (g ∘ e) (f ∘ e)-paired O (g ∘ e) (f ∘ e))
  rw [←old]
  cases sk <;> simp [signed] <;> ring


end Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low
