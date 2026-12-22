module
public import Supplement.PhysicalUpperLineDenseLRScaled
public import Supplement.PhysicalUpperLineDenseLowArmMixed
import all Supplement.PhysicalUpperLineDenseLowPhysicalForms

/-! Both first marginal moments and the sharper centred raw form concern the
physical LR component laws. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low.LR
open Finset Sarkozy.SpectralD Sarkozy.SpectralC Sarkozy.SpectralD.StarMatrix
open Sarkozy.PartV Sarkozy.Labellings Sarkozy.F7Repair Sarkozy.Recentering Sarkozy.Cuts Sarkozy.Extraction
open WeakExtraction Rates
variable {p : ℕ} [Fact p.Prime] {s : Bool}

variable (v : Fin 3) (a : Fin 4) (sv : isRL v=false)
variable (hp : P3≤p) (h3 : p%4=3) (w : WeilBound (ZMod p))
variable (hn : (injLabellings (ZMod p) (G (isRL v))).Nonempty)
include hp h3 w sv

theorem center_form (u t : (I→ZMod p)→ℝ) (hu : (halfLaw hn).expect u=0) (hv : (halfLaw hn).expect t=0) :
    let μ:=halfLaw hn
    |High.form μ (Insertion.channelH (component v a)) u t|≤12.1*rp p*nrm μ u*nrm μ t := by
  let μ:=halfLaw hn
  have rr:=radius hp
  have c:=centered_from_star μ _ _ u t hu (star_bilinear v a sv hp h3 w hn u t hu hv)
    (remainder v a sv hp h3 w hn u t)
  have cost : 12.02*rp p+617000*(rp p)^2≤12.1*rp p := by nlinarith only [mul_le_mul_of_nonneg_right rr.2 rr.1,rr.1]
  exact c.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cost (nrm_nonneg ..)) (nrm_nonneg ..))

theorem one_form (u : (I→ZMod p)→ℝ) (hu : (halfLaw hn).expect u=0) (rev : Bool) :
    let μ:=halfLaw hn
    let H:=Insertion.channelH (p:=p) (component v a)
    |if rev then High.form μ H (fun _=>1) u else High.form μ H u (fun _=>1)|≤227*rp p*nrm μ u := by
  have q:=raw_one (halfLaw hn) _ _ u hu rev (fun f g=>remainder v a sv hp h3 w hn f g)
    (arm v a sv hn h3 w u hu rev)
  have rr:=radius hp
  have m : 226*rp p+617000*(rp p)^2≤227*rp p := by nlinarith only [mul_le_mul_of_nonneg_right rr.2 rr.1,rr.1]
  exact q.trans (mul_le_mul_of_nonneg_right m (nrm_nonneg ..))

theorem mixed_form (f g : (I→ZMod p)→ℝ) (zero : (halfLaw hn).expect f=0 ∨ (halfLaw hn).expect g=0) :
    let μ:=halfLaw hn
    |High.form μ (Insertion.channelH (component v a)) f g|≤240*rp p*nrm μ f*nrm μ g := by
  have rr:=radius hp
  have q:=mixed_of_forms (halfLaw hn) _ f g (mul_nonneg (by norm_num) rr.1)
    (center_form v a sv hp h3 w hn) (one_form v a sv hp h3 w hn) zero
  have cost : 12.1*rp p+227*rp p≤240*rp p := by linarith only [rr.1]
  exact q.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cost (nrm_nonneg ..)) (nrm_nonneg ..))

end Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low.LR
