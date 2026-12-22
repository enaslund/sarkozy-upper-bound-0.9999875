module

public import Supplement.PhysicalUpperLineDenseHighPhysical
public import Supplement.PhysicalUpperLineDenseObservedForms

/-! Comparison with the signed sum of complete physical stars uses the
actual mixture probabilities on all four corrected components. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge.High
open Nine.Soft
open Finset Sarkozy.Labellings Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.PartVRecords Sarkozy.Cuts
open Sarkozy.SpectralC Sarkozy.SpectralD.StarMatrix Sarkozy.Recentering Sarkozy.UpperComparison
variable {p : ℕ} [Fact p.Prime]
variable {X : Type*} [Fintype X]

noncomputable def paired (Q : FiniteLaw (X×X)) (f g : X → ℝ) := Q.expect (fun z=>f z.1*g z.2)

private theorem star_mixture (v : Fin 3) (x y : I → ZMod p) :
    mixtureStars (data v false) x y =
      (componentWeights v).expect (fun a=>star (component v a) x y)-star (original (isRL v)) x y := by
  rw [mixtureStars,Fin.sum_univ_succ]
  simp only [data,Fin.cases_zero,Fin.cases_succ,Rat.cast_neg,Rat.cast_one,neg_one_mul]
  simp only [PSD.entry,Vector.getElem_ofFn]
  change -star (original (isRL v)) x y + (componentWeights v).expect (fun a=>star (component v a) x y)=_
  ring

private theorem form_mean {A : Type*} [Fintype A] (ω : FiniteLaw A) (μ : FiniteLaw X) (K : A → X → X → ℝ) (f g : X → ℝ) :
    form μ (fun x y=>ω.expect (fun a=>K a x y)) f g=ω.expect (fun a=>form μ (K a) f g) := by
  unfold form
  simp only [←FiniteLaw.expect_const_mul,←FiniteLaw.expect_mul_const]
  simp_rw [Cuts.expect_comm μ ω]

theorem mixture_star (v : Fin 3) (hp : P3≤p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (hn : (injLabellings (ZMod p) (G (isRL v))).Nonempty) (hn₂ : (injLabellings (ZMod p) (fullGraph (isRL v))).Nonempty)
    (high : 2^216≤p) (D : ComponentEstimates v hp h3 w hn hn₂)
    (f g : (I → ZMod p) → ℝ) (hf : (halfLaw hn).expect f=0) (hg : (halfLaw hn).expect g=0) :
    let μ := halfLaw hn
    let Q := correctedMixture v hp h3 w hn hn₂ D
    |paired Q f g-paired (oldPair hn₂) f g-form μ (mixtureStars (data v false)) f g| ≤
      (1/2048)*rp p*nrm μ f*nrm μ g := by
  let μ := halfLaw hn
  let ω := componentWeights v
  let q := correctedComponent v hp h3 w hn hn₂ D
  let fee := (1/4096)*rp p*nrm μ f*nrm μ g
  have one : |ω.expect (fun a=>paired (q a).law f g-form μ (star (component v a)) f g)|≤fee :=
    ω.abs_expect_le_const (fun a=>component_star v a hp h3 w hn hn₂ high D f g hf hg)
  have old := old_star high h3 w hn hn₂ f g hf hg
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
  change |(_-_)-(paired (oldPair hn₂) f g-_)|≤fee+fee at all
  apply Eq.trans_le (congrArg (fun x : ℝ=>|x|) (by ring)) (all.trans_eq ?_)
  dsimp [fee,μ]; ring

end Sarkozy.RecordInduction.UpperRepair.DenseMerge.High
