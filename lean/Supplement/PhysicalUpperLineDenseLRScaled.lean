module
public import Supplement.PhysicalUpperLineDenseLREstimates
public import Supplement.PhysicalUpperLineDenseLowArmMass
import all Supplement.PhysicalUpperLineDenseLowPhysicalForms

/-! The weighted complete-star first moment sharply bounds the normalizer,
the two raw marginal ratios and both potentials on the actual LR law. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low.LR
open Finset Sarkozy.SpectralD Sarkozy.SpectralC Sarkozy.SpectralD.StarMatrix
open Sarkozy.PartV Sarkozy.Labellings Sarkozy.F7Repair Sarkozy.Recentering Sarkozy.Cuts Sarkozy.Extraction
open WeakExtraction Rates
variable {p : ℕ} [Fact p.Prime]

variable (v : Fin 3) (a : Fin 4) (sv : isRL v=false)
variable (hp : P3≤p) (h3 : p%4=3) (w : WeilBound (ZMod p))
variable (hn : (injLabellings (ZMod p) (G (isRL v))).Nonempty)
include hp h3 w sv

theorem normalizer :
    Near (rp p) 454 (Insertion.normalizer (halfLaw hn) (component v a)) := by
  let μ:=halfLaw hn
  let D:=component v a
  let H:=Insertion.channelH (p:=p) D
  let S:=High.star (p:=p) D
  let r:=rp p
  have rem:=remainder v a sv hp h3 w hn (fun _=>1) (fun _=>1)
  have lead:=shape_mean v a sv hn h3 w
  simp only [nrm_one,mul_one] at rem
  have eq : High.form μ (fun x y=>H x y-1-S x y) (fun _=>1) (fun _=>1)=
      Insertion.normalizer μ D-1-High.form μ S (fun _=>1) (fun _=>1) := by
    simp only [High.form,one_mul,mul_one,FiniteLaw.expect_sub,FiniteLaw.expect_const]
    rw [Insertion.normalizer_eq]
    rfl
  change |High.form μ (fun x y=>H x y-1-S x y) (fun _=>1) (fun _=>1)|≤_ at rem
  rw [eq] at rem
  rw [←Sarkozy.SpectralD.rp_sq] at lead
  have z := (abs_add_le (Insertion.normalizer μ D-1-High.form μ S (fun _=>1) (fun _=>1))
    (High.form μ S (fun _=>1) (fun _=>1))).trans (add_le_add rem lead)
  rw [sub_add_cancel] at z
  have r0:=radius hp
  exact (abs_iff ..).mpr (z.trans (by nlinarith only [mul_le_mul_of_nonneg_right r0.2 r0.1,r0.1]))

theorem raw_row (x) (hx : x∈injLabellings (ZMod p) (halfGraph (isRL v))) (flip : Bool) :
    let μ:=halfLaw hn
    let D:=component v a
    Near (rp p) 4070 (Insertion.row μ D x flip/Insertion.normalizer μ D) :=
  Rates.ratio hp (Rates.new_row hp h3 w v a hn x hx flip) (normalizer v a sv hp h3 w hn)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem deficits 
    (hn₂ : (injLabellings (ZMod p) (fullGraph (isRL v))).Nonempty) (x) :
    let ν:=rawPair v a hp h3 w hn
    let m:=oldMarginal hn₂
    |m.weight x-mX ν x|≤(7600*rp p)*mX ν x ∧ |m.weight x-mY ν x|≤(7600*rp p)*mY ν x := by
  let μ:=halfLaw hn
  have raw:=Insertion.raw_weights v a hp h3 w hn x
  dsimp only
  rw [Insertion.old_weight hn hn₂ h3 x,raw.1,raw.2]
  by_cases hx : x∈injLabellings (ZMod p) (halfGraph (isRL v))
  · have old:=Rates.ratio hp (Rates.old_row hp h3 w hn x hx) (old_Z hp h3 w hn)
      (by norm_num) (by norm_num : (0:ℝ)≤3510) (by norm_num) (by norm_num)
    have nr:=raw_row v a sv hp h3 w hn x hx
    exact ⟨Rates.diff hp (μ.nonneg _) old (nr false) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      Rates.diff hp (μ.nonneg _) old (nr true) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · have zero : μ.weight x=0 := ite_eq_right hx
    simp only [show (halfLaw hn).weight x=0 from zero,zero_mul,sub_self,abs_zero,mul_zero,le_refl,and_self]

theorem inverses :
    let Z:=Insertion.normalizer (halfLaw hn) (component v a)
    |1/Z-1|≤455*rp p ∧ |1/Z|≤1.0001 := by
  have t:=Low.reciprocal hp (normalizer v a sv hp h3 w hn) (by norm_num)
    (by norm_num : (0:ℝ)≤455) (by norm_num) (by norm_num)
  exact ⟨t,abs_le.mpr ⟨by linarith only [(abs_le.mp t).1,(radius hp).2],by linarith only [(abs_le.mp t).2,(radius hp).2]⟩⟩
end Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low.LR
