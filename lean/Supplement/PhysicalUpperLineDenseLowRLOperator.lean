module
public import Supplement.PhysicalUpperLineDenseLowRLCovariance
public import Supplement.PhysicalUpperLineDenseLowCenteredCorrection
import all Supplement.PhysicalUpperLineDenseLowPhysicalForms

/-! On every selected prime the actual additive RL correction differs from its
complete physical star by at most 2,624,000/p on two centred tests. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low.RL
open Finset Sarkozy.SpectralD Sarkozy.SpectralC Sarkozy.PartV Sarkozy.Labellings Sarkozy.F7Repair
open Sarkozy.Recentering Sarkozy.Cuts Rates
variable {p : ℕ} [Fact p.Prime]

theorem corrected (hp : P3≤p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (hn : (injLabellings (ZMod p) (G (isRL 2))).Nonempty)
    (hn₂ : (injLabellings (ZMod p) (fullGraph (isRL 2))).Nonempty)
    (data : ComponentEstimates 2 hp h3 w hn hn₂) (a : Fin 4) (receipt : Receipt (halfLaw hn) a)
    (f g : (I→ZMod p)→ℝ) (hf : (halfLaw hn).expect f=0) (hg : (halfLaw hn).expect g=0) :
    let μ:=halfLaw hn
    let Q:=correctedComponent 2 hp h3 w hn hn₂ data a
    |Q.law.expect (fun z=>f z.1*g z.2)-High.form μ (High.star (component 2 a)) f g|≤
      (2624000*(rp p)^2)*nrm μ f*nrm μ g := by
  let μ:=halfLaw hn
  let D:=component 2 a
  let H:=Insertion.channelH (p:=p) D
  let S:=High.star (p:=p) D
  let Z:=Insertion.normalizer μ D
  let r:=rp p
  have r0: 0≤r := (radius hp).1
  obtain ⟨A,B,hA,hB,rep⟩:=component_potentials 2 a hp h3 w hn hn₂ data
    (mul_nonneg (by norm_num) r0) (deficits hp h3 w hn a receipt hn₂)
  have fa (x) : |A x|≤23500*r := (hA x).trans_eq (by ring)
  have fb (y) : |B y|≤16000*r := (hB y).trans_eq (by ring)
  have cov:=covariance hp h3 w hn a receipt hn₂ data A B fa fb rep
  have z:=inverses hp h3 w hn a receipt
  have rem:=soft_remainder hp h3 w a hn f g (receipt f g)
  change |High.form μ (fun x y=>H x y-1-S x y) f g|≤2025000*r^2*nrm μ f*nrm μ g at rem
  rw [←Low.compare μ H S f g hf] at rem
  have h:=centered_correction μ H S f g A B r0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hf hg fa fb (cov f hf).1 (cov g hg).2 z.1 z.2 (center_form hp h3 w hn a receipt)
    (one_form hp h3 w hn a receipt f hf false) (one_form hp h3 w hn a receipt g hg true) rem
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
end Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low.RL
