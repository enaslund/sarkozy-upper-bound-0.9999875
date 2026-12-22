module

public import Supplement.PhysicalUpperLineDenseLowMixedForms
public import Supplement.PhysicalUpperLineDenseLowMasks
import all Supplement.PhysicalUpperLineDenseHighCentered

/-! Transport of the low-band component receipts to the normalized and corrected
physical pair. The two-witness certificate enters through its exact numeric price. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low
open Finset Sarkozy.SpectralD Sarkozy.SpectralC Sarkozy.SpectralD.StarMatrix
open Sarkozy.PartVRecords Sarkozy.PartV Sarkozy.Labellings Sarkozy.F7Repair Sarkozy.Recentering Sarkozy.Cuts Sarkozy.Extraction
open WeakExtraction Rates
variable {p : ℕ} [Fact p.Prime] {s : Bool}

omit [Fact p.Prime] in
private theorem reciprocal {b d z : ℝ} (big : P3≤p) (zz : Near (rp p) b z)
    (b0 : 0≤b) (d0 : 0≤d) (small : b*(1/13500000)<1) (gate : b≤d*(1-b*(1/13500000))) :
    |1/z-1|≤d*rp p := by
  apply (abs_iff ..).mp
  exact Rates.ratio big (show Near (rp p) 0 1 by constructor <;> simp) zz b0 d0 small (by simpa using gate)

private theorem compare {X : Type*} [Fintype X] (μ : FiniteLaw X) (H S : X→X→ℝ) (f g : X→ℝ)
    (hf : μ.expect f=0) : High.form μ H f g-High.form μ S f g=
      High.form μ (fun x y=>H x y-1-S x y) f g := by
  rw [High.form_sub μ (fun x y=>H x y-1) S,High.drop_one μ H f g (Or.inl hf)]

theorem soft_remainder (big : P3≤p) (h3 : p%4=3) (w : WeilBound (ZMod p)) (a : Fin 4)
    (hn : (injLabellings (ZMod p) (G (isRL 2))).Nonempty) (f g : (I→ZMod p)→ℝ)
    (ns : |High.form (halfLaw hn) (nonstar (component 2 a)) f g|≤
      (2007000/(p:ℝ))*nrm (halfLaw hn) f*nrm (halfLaw hn) g) :
    let D:=component 2 a
    let μ:=halfLaw hn
    |High.form μ (fun x y=>Insertion.channelH D x y-1-High.star D x y) f g| ≤
      (2025000*(rp p)^2)*nrm μ f*nrm μ g := by
  let D:=component 2 a
  let μ:=halfLaw hn
  have p3 : P3≤p := big
  have c:=component_collision p3 h3 w 2 a hn f g
  change |High.form μ (collisionPart D) f g|≤(17976/(p:ℝ))*nrm μ f*nrm μ g at c
  have eq : (fun x y : I→ZMod p=>Insertion.channelH D x y-1-High.star D x y)=
      (fun x y=>nonstar D x y-collisionPart D x y) := by
    funext x y
    change Hdense _ x y-1-softStarPart _ x y=_
    rw [raw_expansion]
    ring
  dsimp only
  rw [eq,High.form_sub]
  have fee : 2007000/(p:ℝ)+17976/p≤2025000*(rp p)^2 := by
    rw [Sarkozy.SpectralD.rp_sq,div_eq_mul_inv,div_eq_mul_inv,←add_mul]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  exact (abs_sub ..).trans ((add_le_add ns c).trans (by
    rw [←add_mul,←add_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right fee (nrm_nonneg ..)) (nrm_nonneg ..)))

theorem old_price (hp : P3≤p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (hn : (injLabellings (ZMod p) (G s)).Nonempty) (hn₂ : (injLabellings (ZMod p) (fullGraph s)).Nonempty)
    (f g : (I→ZMod p)→ℝ) (hf : (halfLaw hn).expect f=0) (hg : (halfLaw hn).expect g=0) :
    let μ:=halfLaw hn
    |(oldPair hn₂).expect (fun z=>f z.1*g z.2)-High.form μ (High.star (original s)) f g|≤
      (388000*(rp p)^2)*nrm μ f*nrm μ g := by
  let μ:=halfLaw hn
  let D:=original s
  let H:=Insertion.channelH (p:=p) D
  let S:=High.star (p:=p) D
  let Z:=Insertion.normalizer μ D
  let r:=rp p
  have h4:=DLK.fourCycleBound DLK.Incidence.fourCycle (p:=p) (by omega)
  have r0:=radius hp
  have t:=reciprocal hp (old_Z hp h3 w hn) (by norm_num) (by norm_num : (0:ℝ)≤401) (by norm_num) (by norm_num)
  have rem:=old_remainder hp h3 w h4 hn f g
  rw [div_eq_mul_inv,←Sarkozy.SpectralD.rp_sq] at rem
  have old:=old_star_centered hp h3 w hn f g hf hg
  have base:=centered_from_star μ H S f g hf old rem
  have rate : 6*r+385080*r^2≤7*r := by
    nlinarith only [mul_le_mul_of_nonneg_right r0.2 r0.1,r0.1]
  have k:=base.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right rate (nrm_nonneg ..)) (nrm_nonneg ..))
  have out:=mul_le_mul t k (abs_nonneg _) (mul_nonneg (by norm_num) r0.1)
  dsimp only
  rw [oldPair_expect hn hn₂ h3 (fun x y=>f x*g y)]
  have exp : μ.expect (fun x=>μ.expect (fun y=>Kdense μ (fun i j=>(D i j:ℝ)) x y*(f x*g y)))=(1/Z)*High.form μ H f g := by
    rw [High.form,←FiniteLaw.expect_const_mul]
    apply μ.expect_congr
    intro x
    rw [←FiniteLaw.expect_const_mul]
    apply μ.expect_congr
    intro y
    change (H x y/Z)*(f x*g y)=_
    ring
  rw [exp]
  change |1/Z*High.form μ H f g-High.form μ S f g|≤_
  have err := (abs_add_le ((1/Z-1)*High.form μ H f g) (High.form μ H f g-High.form μ S f g)).trans
    (add_le_add ((abs_mul ..).le.trans out) ((compare μ H S f g hf) ▸ rem))
  rw [show (1/Z-1)*High.form μ H f g+(High.form μ H f g-High.form μ S f g)=1/Z*High.form μ H f g-High.form μ S f g by ring] at err
  apply err.trans
  have n:=mul_nonneg (mul_nonneg (sq_nonneg r) (nrm_nonneg μ f)) (nrm_nonneg μ g)
  change _≤388000*r^2*nrm μ f*nrm μ g
  nlinarith only [n]

end Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low
