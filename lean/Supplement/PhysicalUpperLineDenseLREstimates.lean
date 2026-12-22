module
public import Supplement.PhysicalUpperLineDenseLRComponent
public import Supplement.PhysicalUpperLineDenseLRArmBudget
public import Supplement.PhysicalUpperLineDenseLowRLCovariance
public import Supplement.PhysicalUpperLineDenseLowArmMass
import all Supplement.PhysicalUpperLineDenseLowPhysicalForms

/-! Raw physical LR costs on the original 18-site chart, for every actual
component and either published mixture. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low.LR
open Finset Sarkozy.SpectralD Sarkozy.SpectralD.StarMatrix Sarkozy.SpectralC Sarkozy.PartVRecords Sarkozy.PartV Sarkozy.Labellings Sarkozy.F7Repair
open Sarkozy.Recentering Sarkozy.Cuts Sarkozy.Extraction WeakExtraction Rates
variable {p : ℕ} [Fact p.Prime]

private theorem same (v : Fin 3) (a : Fin 4) (sv : isRL v=false) : component v a=component 0 a := by
  fin_cases v
  · rfl
  · rfl
  · simp [isRL] at sv

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

theorem arm (v : Fin 3) (a : Fin 4) (sv : isRL v=false) (hn : (injLabellings (ZMod p) (G (isRL v))).Nonempty)
    (h3 : p%4=3) (w : WeilBound (ZMod p)) (f : (I→ZMod p)→ℝ) (hf : (halfLaw hn).expect f=0) (rev : Bool) :
    let μ:=halfLaw hn
    let K:=High.star (p:=p) (component v a)
    |if rev then High.form μ K (fun _=>1) f else High.form μ K f (fun _=>1)|≤226*rp p*nrm μ f := by
  have pos:0≤rp p:=by unfold rp; positivity
  dsimp only
  rw [same v a sv]
  cases rev
  · exact (Arms.one_side hn _ (by omega) w f hf).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (arm_gate a).1) pos) (nrm_nonneg ..))
  · simp only [ite_true]
    rw [Arms.swap _ h3]
    exact (Arms.one_side hn _ (by omega) w f hf).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (arm_gate a).2.1) pos) (nrm_nonneg ..))

theorem shape_mean (v : Fin 3) (a : Fin 4) (sv : isRL v=false) (hn : (injLabellings (ZMod p) (G (isRL v))).Nonempty)
    (h3 : p%4=3) (w : WeilBound (ZMod p)) :
    let μ:=halfLaw hn
    |High.form μ (High.star (component v a)) (fun _=>1) (fun _=>1)|≤452*rp p+426*(p:ℝ)⁻¹ := by
  dsimp only
  rw [same v a sv]
  apply (Arms.mean_bound hn h3 w _).trans
  apply add_le_add
  · apply mul_le_mul_of_nonneg_right _ (by unfold rp; positivity)
    exact_mod_cast (add_le_add (arm_gate a).1 (arm_gate a).2.1)
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast (arm_gate a).2.2) (by positivity)

theorem star_bilinear (v : Fin 3) (a : Fin 4) (sv : isRL v=false) (hp : P3≤p) (h3 : p%4=3)
    (w : WeilBound (ZMod p)) (hn : (injLabellings (ZMod p) (G (isRL v))).Nonempty)
    (f g : (I→ZMod p)→ℝ) (hf : (halfLaw hn).expect f=0) (hg : (halfLaw hn).expect g=0) :
    let μ:=halfLaw hn
    |High.form μ (High.star (component v a)) f g|≤12.02*rp p*nrm μ f*nrm μ g := by
  fin_cases v
  · exact star_centered hp h3 w hn a f g hf hg
  · exact star_centered hp h3 w hn a f g hf hg
  · contradiction

theorem remainder (v : Fin 3) (a : Fin 4) (sv : isRL v=false) (hp : P3≤p) (h3 : p%4=3)
    (w : WeilBound (ZMod p)) (hn : (injLabellings (ZMod p) (G (isRL v))).Nonempty) (f g : (I→ZMod p)→ℝ) :
    let D:=component v a
    let μ:=halfLaw hn
    |High.form μ (fun x y=>Insertion.channelH D x y-1-High.star D x y) f g|≤
      (617000*(rp p)^2)*nrm μ f*nrm μ g := by
  let D:=component v a
  let μ:=halfLaw hn
  have ns:=softened_LR v a sv ((by decide : 2^47≤P3).trans hp) w hn f g
  have c:=component_collision hp h3 w v a hn f g
  have coeff : (if isRL v then (17976:ℝ) else 14712)=14712 := by rw [sv]; rfl
  rw [coeff] at c
  have eq : (fun x y : I→ZMod p=>Insertion.channelH D x y-1-High.star D x y)=
      (fun x y=>nonstar D x y-collisionPart D x y) := by
    funext x y
    change Hdense _ x y-1-softStarPart _ x y=_
    rw [raw_expansion]
    ring
  dsimp only
  rw [eq,High.form_sub]
  have fee : 602000/(p:ℝ)+14712/p≤617000*(rp p)^2 := by
    rw [Sarkozy.SpectralD.rp_sq,div_eq_mul_inv,div_eq_mul_inv,←add_mul]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  exact (abs_sub ..).trans ((add_le_add ns c).trans (by
    rw [←add_mul,←add_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right fee (nrm_nonneg ..)) (nrm_nonneg ..)))
end Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low.LR
