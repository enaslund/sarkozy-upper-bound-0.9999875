module
public import Supplement.PhysicalUpperLineDenseLRSigned
public import Supplement.PhysicalUpperLineDenseHighEmission
import all Supplement.PhysicalUpperLineDenseHighEmission

/-! The low-range LR comparison on the actual signed emitted matrices. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low.LR
open Finset Matrix Sarkozy.Labellings Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.PartVRecords Sarkozy.Cuts
open Sarkozy.SpectralC Sarkozy.SpectralD.StarMatrix Sarkozy.Recentering Sarkozy.UpperComparison
open Sarkozy.F7Repair UpperPrime.EL.Observed EmittedTensor
variable {p : ℕ} [Fact p.Prime]
open High Sarkozy.Extraction WeakExtraction
open Sarkozy.RecordInduction.Selected.Repair.DenseRecords.LRTier
theorem emitted_change (v : Fin 3) (sv : isRL v=false) (hp : P3≤p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (hn : (injLabellings (ZMod p) (G (isRL v))).Nonempty) (hn₂ : (injLabellings (ZMod p) (fullGraph (isRL v))).Nonempty)
    (t : Tier) (big : cutoff t≤p) (D : ComponentEstimates v hp h3 w hn hn₂)
    (φ : pattern (LineSwap.state (isRL v))) (changed : upperFate (ordinary _ φ)=.changed)
    (f g : Output p → ℝ) (sk : Bool) :
    let O := (graphLaw _ hn₂).map (read φ)
    let Q := (densePrimeLayer v hp h3 w hn hn₂ D φ changed).law.map (read φ)
    |NormBoundsPaper2.chg1 (Nine.Strict.matrixOf Q) (Nine.Strict.matrixOf O) (1/2) (if sk then -(1/2) else 1/2)
      (if sk then 0 else 1) f g| ≤ rp p*((cap v false sk:ℝ)-(rebate v sk:ℝ)+(allowance t:ℝ))*nrm (margX O) f*nrm (margX O) g := by
  let s := isRL v
  let Q := correctedMixture v hp h3 w hn hn₂ D
  let O := oldPair hn₂
  let e := output (p:=p) s φ
  have obs (u : Output p → ℝ) : Observable observedSites (fun x=>((u ∘ e) x:ℂ)) :=
    emittedTest_observable s φ (fun y=>(u y:ℂ))
  have price := LR.physical_signed v sv hp h3 w hn hn₂ t big D (f ∘ e) (g ∘ e) (obs f) (obs g) sk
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


end Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low.LR
