module
public import Supplement.PhysicalUpperLineDenseLowRLScaled
public import Supplement.PhysicalUpperLineDenseLowArmMixed
import all Supplement.PhysicalUpperLineDenseLowPhysicalForms

/-! Both first marginal moments and the sharper centred raw form concern the
unchanged physical old and RL component laws. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low.RL
open Finset Sarkozy.SpectralD Sarkozy.SpectralC Sarkozy.SpectralD.StarMatrix
open Sarkozy.PartV Sarkozy.Labellings Sarkozy.F7Repair Sarkozy.Recentering Sarkozy.Cuts Sarkozy.Extraction
open WeakExtraction Rates
variable {p : ℕ} [Fact p.Prime] {s : Bool}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem old_arm_cost (s : Bool) : Arms.cost (original s)≤198 := by cases s <;> decide +kernel

theorem target_form (hp : P3≤p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (hn : (injLabellings (ZMod p) (G s)).Nonempty) (hn₂ : (injLabellings (ZMod p) (fullGraph s)).Nonempty)
    (f : (I→ZMod p)→ℝ) (hf : (halfLaw hn).expect f=0) :
    |(oldMarginal hn₂).expect f|≤200*rp p*nrm (halfLaw hn) f := by
  let μ:=halfLaw hn
  let D:=original s
  let H:=Insertion.channelH (p:=p) D
  let S:=High.star (p:=p) D
  let Z:=Insertion.normalizer μ D
  let r:=rp p
  have rr:=radius hp
  have h4:=DLK.fourCycleBound DLK.Incidence.fourCycle (p:=p) (by omega)
  have ns (u v) : |High.form μ (fun x y=>H x y-1-S x y) u v|≤385080*r^2*nrm μ u*nrm μ v := by
    have rem:=old_remainder hp h3 w h4 hn u v
    rwa [div_eq_mul_inv,←Sarkozy.SpectralD.rp_sq] at rem
  have arm : |High.form μ S f (fun _=>1)|≤198*r*nrm μ f := (Arms.one_side hn D (by omega) w f hf).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast old_arm_cost s) rr.1) (nrm_nonneg ..))
  have row:=raw_one μ H S f hf false ns arm
  change |High.form μ H f (fun _=>1)|≤(198*r+385080*r^2)*nrm μ f at row
  have fee : 198*r+385080*r^2≤199*r := by nlinarith only [mul_le_mul_of_nonneg_right rr.2 rr.1,rr.1]
  have t:=Low.reciprocal hp (old_Z hp h3 w hn) (by norm_num) (by norm_num : (0:ℝ)≤401) (by norm_num) (by norm_num)
  have tz : |1/Z|≤1.0001 := abs_le.mpr ⟨by linarith only [(abs_le.mp t).1,rr.2],by linarith only [(abs_le.mp t).2,rr.2]⟩
  have form : (oldMarginal hn₂).expect f = (1/Z)*High.form μ H f (fun _=>1) := by
    rw [←(oldPair_marginals hn₂).1,FiniteLaw.expect_map]
    change (oldPair hn₂).expect (fun z=>f z.1)=_
    rw [oldPair_expect hn hn₂ h3 (fun x _=>f x)]
    rw [High.form,←FiniteLaw.expect_const_mul]
    apply μ.expect_congr
    intro x
    rw [←FiniteLaw.expect_const_mul]
    apply μ.expect_congr
    intro y
    change H x y/Z*f x=_
    ring
  rw [form,abs_mul]
  exact (mul_le_mul tz (row.trans (mul_le_mul_of_nonneg_right fee (nrm_nonneg ..))) (abs_nonneg _) (by norm_num)).trans
    (by nlinarith only [mul_nonneg rr.1 (nrm_nonneg μ f)])

variable (hp : P3≤p) (h3 : p%4=3) (w : WeilBound (ZMod p))
variable (hn : (injLabellings (ZMod p) (G (isRL 2))).Nonempty) (a : Fin 4) (receipt : Receipt (halfLaw hn) a)
include hp h3 w receipt

theorem center_form (u v : (I→ZMod p)→ℝ) (hu : (halfLaw hn).expect u=0) (hv : (halfLaw hn).expect v=0) :
    let μ:=halfLaw hn
    |High.form μ (Insertion.channelH (component 2 a)) u v|≤11.25*rp p*nrm μ u*nrm μ v := by
  let μ:=halfLaw hn
  have rr:=radius hp
  have c:=centered_from_star μ _ _ u v hu (rl_star_centered hp h3 w hn a u v hu hv)
    (soft_remainder hp h3 w a hn u v (receipt u v))
  have cost : 11.06*rp p+2025000*(rp p)^2≤11.25*rp p := by nlinarith only [mul_le_mul_of_nonneg_right rr.2 rr.1,rr.1]
  exact c.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cost (nrm_nonneg ..)) (nrm_nonneg ..))

theorem one_form (u : (I→ZMod p)→ℝ) (hu : (halfLaw hn).expect u=0) (rev : Bool) :
    let μ:=halfLaw hn
    let H:=Insertion.channelH (p:=p) (component 2 a)
    |if rev then High.form μ H (fun _=>1) u else High.form μ H u (fun _=>1)|≤188*rp p*nrm μ u := by
  have q:=raw_one (halfLaw hn) _ _ u hu rev (fun f g=>soft_remainder hp h3 w a hn f g (receipt f g))
    (Arms.rl_arm hn h3 w a u hu rev)
  have rr:=radius hp
  have m : 187*rp p+2025000*(rp p)^2≤188*rp p := by nlinarith only [mul_le_mul_of_nonneg_right rr.2 rr.1,rr.1]
  exact q.trans (mul_le_mul_of_nonneg_right m (nrm_nonneg ..))

theorem mixed_form (f g : (I→ZMod p)→ℝ) (zero : (halfLaw hn).expect f=0 ∨ (halfLaw hn).expect g=0) :
    let μ:=halfLaw hn
    |High.form μ (Insertion.channelH (component 2 a)) f g|≤200*rp p*nrm μ f*nrm μ g := by
  have rr:=radius hp
  have q:=mixed_of_forms (halfLaw hn) _ f g (mul_nonneg (by norm_num) rr.1)
    (center_form hp h3 w hn a receipt) (one_form hp h3 w hn a receipt) zero
  have cost : 11.25*rp p+188*rp p≤200*rp p := by linarith only [rr.1]
  exact q.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cost (nrm_nonneg ..)) (nrm_nonneg ..))

end Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low.RL
