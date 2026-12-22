module
public import Supplement.PhysicalUpperLineDenseLROperator
import all Supplement.PhysicalUpperLineDenseHighMixture

/-! The low-range receipt bounds the comparison of the full corrected LR mixture
with the signed sum of its physical complete stars. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low.LR
open Nine.Soft
open Finset Sarkozy.Labellings Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.PartVRecords Sarkozy.Cuts
open Sarkozy.SpectralC Sarkozy.SpectralD.StarMatrix Sarkozy.Recentering Sarkozy.UpperComparison
variable {p : ℕ} [Fact p.Prime]
open High Sarkozy.Extraction WeakExtraction
theorem mixture_star (v : Fin 3) (sv : isRL v=false) (hp : P3≤p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (hn : (injLabellings (ZMod p) (G (isRL v))).Nonempty) (hn₂ : (injLabellings (ZMod p) (fullGraph (isRL v))).Nonempty)
    (D : ComponentEstimates v hp h3 w hn hn₂)
    (f g : (I → ZMod p) → ℝ) (hf : (halfLaw hn).expect f=0) (hg : (halfLaw hn).expect g=0) :
    let μ := halfLaw hn
    let Q := correctedMixture v hp h3 w hn hn₂ D
    |paired Q f g-paired (oldPair hn₂) f g-form μ (mixtureStars (data v false)) f g| ≤
      (1694000*(rp p)^2)*nrm μ f*nrm μ g := by
  let μ := halfLaw hn
  let ω := componentWeights v
  let q := correctedComponent v hp h3 w hn hn₂ D
  let fee := (1306000*(rp p)^2)*nrm μ f*nrm μ g
  have one : |ω.expect (fun a=>paired (q a).law f g-form μ (star (component v a)) f g)|≤fee :=
    ω.abs_expect_le_const (fun a=>corrected v sv hp h3 w hn hn₂ D a f g hf hg)
  have old := old_price hp h3 w hn hn₂ f g hf hg
  have all := (abs_sub _ _).trans (add_le_add one old)
  simp only [FiniteLaw.expect_sub] at all
  dsimp only
  have summ : form μ (mixtureStars (data v false)) f g =
      ω.expect (fun a=>form μ (star (component v a)) f g)-form μ (star (original (isRL v))) f g := by
    calc _ = form μ (fun x y=>ω.expect (fun a=>star (component v a) x y)-star (original (isRL v)) x y) f g :=
               congrArg (fun K=>form μ K f g) (funext (fun x=>funext (star_mixture v x)))
         _ = _ := (form_sub μ (fun x y=>ω.expect (fun a=>star (component v a) x y)) (star (original (isRL v))) f g).trans
           (congrArg (·-form μ (star (original (isRL v))) f g) (form_mean ω μ (fun a=>star (component v a)) f g))
  change |(FiniteLaw.mixture ω (fun a=>(q a).law)).expect _ - paired (oldPair hn₂) f g - form μ _ f g|≤_
  rw [summ,FiniteLaw.expect_mixture]
  change |(ω.expect fun a=>paired (q a).law f g)-paired (oldPair hn₂) f g-(_-_)|≤_
  change |(_-_)-(paired (oldPair hn₂) f g-_)|≤fee+(388000*(rp p)^2)*nrm μ f*nrm μ g at all
  apply Eq.trans_le (congrArg (fun x : ℝ=>|x|) (by ring)) (all.trans_eq ?_)
  dsimp only [fee]
  ring

end Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low.LR
