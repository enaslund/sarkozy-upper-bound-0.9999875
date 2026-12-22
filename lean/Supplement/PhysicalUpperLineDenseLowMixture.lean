module
public import Supplement.PhysicalUpperLineDenseLowRLOperator
import all Supplement.PhysicalUpperLineDenseHighMixture

/-! The low-range receipt bounds the comparison of the full corrected RL mixture
with the signed sum of its physical complete stars. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low
open Nine.Soft
open Finset Sarkozy.Labellings Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.PartVRecords Sarkozy.Cuts
open Sarkozy.SpectralC Sarkozy.SpectralD.StarMatrix Sarkozy.Recentering Sarkozy.UpperComparison
variable {p : ℕ} [Fact p.Prime]
open High Sarkozy.Extraction WeakExtraction
theorem mixture_star (hp : P3≤p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (hn : (injLabellings (ZMod p) (G (isRL 2))).Nonempty) (hn₂ : (injLabellings (ZMod p) (fullGraph (isRL 2))).Nonempty)
    (D : ComponentEstimates 2 hp h3 w hn hn₂)
    (certificate : ∀ a u v, |High.form (halfLaw hn) (nonstar (component 2 a)) u v|≤
      (2007000/(p:ℝ))*nrm (halfLaw hn) u*nrm (halfLaw hn) v)
    (f g : (I → ZMod p) → ℝ) (hf : (halfLaw hn).expect f=0) (hg : (halfLaw hn).expect g=0) :
    let μ := halfLaw hn
    let Q := correctedMixture 2 hp h3 w hn hn₂ D
    |paired Q f g-paired (oldPair hn₂) f g-form μ (mixtureStars (data 2 false)) f g| ≤
      (28/125)*rp p*nrm μ f*nrm μ g := by
  let μ := halfLaw hn
  let ω := componentWeights 2
  let q := correctedComponent 2 hp h3 w hn hn₂ D
  let fee := (2624000*(rp p)^2)*nrm μ f*nrm μ g
  have one : |ω.expect (fun a=>paired (q a).law f g-form μ (star (component 2 a)) f g)|≤fee :=
    ω.abs_expect_le_const (fun a=>RL.corrected hp h3 w hn hn₂ D a (certificate a) f g hf hg)
  have old := old_price hp h3 w hn hn₂ f g hf hg
  have all := (abs_sub _ _).trans (add_le_add one old)
  simp only [FiniteLaw.expect_sub] at all
  dsimp only
  have summ : form μ (mixtureStars (data 2 false)) f g =
      ω.expect (fun a=>form μ (star (component 2 a)) f g)-form μ (star (original (isRL 2))) f g := by
    calc _ = form μ (fun x y=>ω.expect (fun a=>star (component 2 a) x y)-star (original (isRL 2)) x y) f g :=
               congrArg (fun K=>form μ K f g) (funext (fun x=>funext (star_mixture 2 x)))
         _ = _ := (form_sub μ (fun x y=>ω.expect (fun a=>star (component 2 a) x y)) (star (original (isRL 2))) f g).trans
           (congrArg (·-form μ (star (original (isRL 2))) f g) (form_mean ω μ (fun a=>star (component 2 a)) f g))
  change |(FiniteLaw.mixture ω (fun a=>(q a).law)).expect _ - paired (oldPair hn₂) f g - form μ _ f g|≤_
  rw [summ,FiniteLaw.expect_mixture]
  change |(ω.expect fun a=>paired (q a).law f g)-paired (oldPair hn₂) f g-(_-_)|≤_
  change |(_-_)-(paired (oldPair hn₂) f g-_)|≤fee+(388000*(rp p)^2)*nrm μ f*nrm μ g at all
  apply Eq.trans_le (congrArg (fun x : ℝ=>|x|) (by ring)) (all.trans ?_)
  dsimp only [fee]
  have rr:=Rates.radius hp
  rw [←add_mul,←add_mul,←add_mul]
  apply mul_le_mul_of_nonneg_right _ (nrm_nonneg ..)
  apply mul_le_mul_of_nonneg_right _ (nrm_nonneg ..)
  nlinarith only [mul_le_mul_of_nonneg_right rr.2 rr.1,rr.1]


end Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low
