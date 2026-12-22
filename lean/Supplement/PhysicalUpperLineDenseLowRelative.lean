module

public import Supplement.PhysicalUpperLineDenseLowOldStars
public import Supplement.PhysicalUpperLineDenseLowRates
public import Supplement.PhysicalUpperLineDenseLowPhysicalRepair

/-! At every selected upper prime both marginals of every raw component differ from the joint target
by at most 10,800/√p of their own mass. The old normalizer uses the full star mean
and the exhaustive residual bound, improving its pin-by-pin estimate. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low
open Finset Sarkozy.SpectralD Sarkozy.SpectralC Sarkozy.SpectralD.StarMatrix Sarkozy.PartV
open Sarkozy.Labellings Sarkozy.F7Repair Sarkozy.Recentering Sarkozy.Cuts
open Rates
variable {p : ℕ} [Fact p.Prime] {s : Bool}

theorem old_Z (hp : P3≤p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (hn : (injLabellings (ZMod p) (G s)).Nonempty) :
    Near (rp p) 400 (Insertion.normalizer (halfLaw hn) (original s)) := by
  let μ:=halfLaw hn
  let D:=original s
  let H:=Insertion.channelH (p:=p) D
  let S:=High.star (p:=p) D
  have p3 : P3≤p := hp
  have h4:=DLK.fourCycleBound DLK.Incidence.fourCycle (p:=p) (by omega)
  have rem:=old_remainder p3 h3 w h4 hn (fun _=>1) (fun _=>1)
  have lead:=old_star_mean p3 h3 w hn
  simp only [nrm_one,mul_one] at rem
  have eq : High.form μ (fun x y=>H x y-1-S x y) (fun _=>1) (fun _=>1)=
      Insertion.normalizer μ D-1-High.form μ S (fun _=>1) (fun _=>1) := by
    simp only [High.form,one_mul,mul_one,FiniteLaw.expect_sub,FiniteLaw.expect_const]
    rw [Insertion.normalizer_eq]
    rfl
  change |High.form μ (fun x y=>H x y-1-S x y) (fun _=>1) (fun _=>1)|≤_ at rem
  rw [eq] at rem
  have rr:=radius hp
  have inv : (p:ℝ)⁻¹=(rp p)^2 := (Sarkozy.SpectralD.rp_sq (p:=p)).symm
  have fee : 385080/(p:ℝ)+252/p ≤ 40*rp p := by
    rw [div_eq_mul_inv,div_eq_mul_inv,inv]
    have small := mul_le_mul_of_nonneg_right rr.2 rr.1
    nlinarith only [small,rr.1]
  apply (abs_iff ..).mpr
  change |Insertion.normalizer μ D-1|≤_
  have step: |Insertion.normalizer μ D-1| ≤ 385080/(p:ℝ)+(360*rp p+252/p) := by
    have b:=(abs_add_le (Insertion.normalizer μ D-1-High.form μ S (fun _=>1) (fun _=>1))
      (High.form μ S (fun _=>1) (fun _=>1))).trans (add_le_add rem lead)
    rwa [sub_add_cancel] at b
  linarith only [step,fee]

theorem new_Z (hp : P3≤p) (h3 : p%4=3) (w : WeilBound (ZMod p)) (v : Fin 3) (a : Fin 4)
    (hn : (injLabellings (ZMod p) (G (isRL v))).Nonempty) :
    Near (rp p) 3600 (Insertion.normalizer (halfLaw hn) (component v a)) :=
  Insertion.normalizer_of_rows hn _ _ (fun x hx=>Rates.new_row hp h3 w v a hn x hx false)

theorem scaled_deficits (v : Fin 3) (a : Fin 4) (hp : P3≤p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (hn : (injLabellings (ZMod p) (G (isRL v))).Nonempty)
    (hn₂ : (injLabellings (ZMod p) (fullGraph (isRL v))).Nonempty) (x : I→ZMod p) :
    let ν:=rawPair v a hp h3 w hn
    let m:=oldMarginal hn₂
    |m.weight x-mX ν x|≤(10800*rp p)*mX ν x ∧ |m.weight x-mY ν x|≤(10800*rp p)*mY ν x := by
  let μ:=halfLaw hn
  have raw:=Insertion.raw_weights v a hp h3 w hn x
  dsimp only
  rw [Insertion.old_weight hn hn₂ h3 x,raw.1,raw.2]
  by_cases hx : x∈injLabellings (ZMod p) (halfGraph (isRL v))
  · have old:=Rates.ratio hp (Rates.old_row hp h3 w hn x hx) (old_Z hp h3 w hn)
      (by norm_num) (by norm_num : (0:ℝ)≤3510) (by norm_num) (by norm_num)
    have new (flip : Bool) := Rates.ratio hp (Rates.new_row hp h3 w v a hn x hx flip) (new_Z hp h3 w v a hn)
      (by norm_num) (by norm_num : (0:ℝ)≤7210) (by norm_num) (by norm_num)
    exact ⟨Rates.diff hp (μ.nonneg _) old (new false) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      Rates.diff hp (μ.nonneg _) old (new true) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · have zero : μ.weight x=0 := ite_eq_right hx
    simp only [show (halfLaw hn).weight x=0 from zero,zero_mul,sub_self,abs_zero,mul_zero,le_refl,and_self]

end Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low
