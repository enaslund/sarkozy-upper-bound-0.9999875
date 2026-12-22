module
public import Supplement.PhysicalUpperLineDenseLRBias
public import Supplement.PhysicalUpperLineDenseLowCenteredCorrection
import all Supplement.PhysicalUpperLineDenseLowPhysicalForms

/-! On every selected prime the actual additive LR correction differs from its
complete physical star by at most 1,306,000/p on two centred tests. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low.LR
open Finset Sarkozy.SpectralD Sarkozy.SpectralC Sarkozy.PartV Sarkozy.Labellings Sarkozy.F7Repair
open Sarkozy.Recentering Sarkozy.Cuts Rates
variable {p : ℕ} [Fact p.Prime]

theorem corrected (v : Fin 3) (sv : isRL v=false) (hp : P3≤p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (hn : (injLabellings (ZMod p) (G (isRL v))).Nonempty)
    (hn₂ : (injLabellings (ZMod p) (fullGraph (isRL v))).Nonempty)
    (data : ComponentEstimates v hp h3 w hn hn₂) (a : Fin 4) 
    (f g : (I→ZMod p)→ℝ) (hf : (halfLaw hn).expect f=0) (hg : (halfLaw hn).expect g=0) :
    let μ:=halfLaw hn
    let Q:=correctedComponent v hp h3 w hn hn₂ data a
    |Q.law.expect (fun z=>f z.1*g z.2)-High.form μ (High.star (component v a)) f g|≤
      (1306000*(rp p)^2)*nrm μ f*nrm μ g := by
  let μ:=halfLaw hn
  let D:=component v a
  let H:=Insertion.channelH (p:=p) D
  let S:=High.star (p:=p) D
  let Z:=Insertion.normalizer μ D
  let r:=rp p
  have r0: 0≤r := (radius hp).1
  obtain ⟨A,B,hA,hB,rep⟩:=component_potentials v a hp h3 w hn hn₂ data
    (mul_nonneg (by norm_num) r0) (deficits v a sv hp h3 w hn hn₂)
  have fa (x) : |A x|≤23820*r := (hA x).trans (by nlinarith only [r0])
  have fb (y) : |B y|≤16220*r := (hB y).trans (by nlinarith only [r0])
  have cov:=covariance v a sv hp h3 w hn hn₂ data A B fa fb rep
  have z:=inverses v a sv hp h3 w hn
  have rem:=remainder v a sv hp h3 w hn f g
  change |High.form μ (fun x y=>H x y-1-S x y) f g|≤617000*r^2*nrm μ f*nrm μ g at rem
  rw [←Low.compare μ H S f g hf] at rem
  have h:=centered_correction μ H S f g A B r0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hf hg fa fb (cov f hf).1 (cov g hg).2 z.1 z.2 (center_form v a sv hp h3 w hn)
    (one_form v a sv hp h3 w hn f hf false) (one_form v a sv hp h3 w hn g hg true) rem
  dsimp only
  apply Eq.trans_le (congrArg (fun z=>|z-High.form μ S f g|) ?_) (h.trans ?_)
  · simp only [FiniteLaw.expect,High.form,Fintype.sum_prod_type,rep,mul_sum]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    change (μ.weight x*μ.weight y*(H x y/Z)*(1+A x+B y))*(f x*g y)=_
    ring
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg r)) (nrm_nonneg μ f)) (nrm_nonneg μ g)
end Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low.LR
