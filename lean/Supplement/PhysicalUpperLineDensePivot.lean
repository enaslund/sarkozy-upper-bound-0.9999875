module

public import Supplement.PhysicalUpperLineDenseHalf
public import Supplement.PhysicalUpperLineDenseRebates
public import Sarkozy.SpectralD.GraphLawBridge
public import Sarkozy.SpectralC.CondExp
public import Sarkozy.Extraction.CollisionCorollaries

/-! The physical eighteen-site graph supplies the pinned conditional
probability bound D*/p used to project dense merge stars. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge
open Finset Sarkozy.SpectralD Sarkozy.SpectralC Sarkozy.Labellings Sarkozy.Extraction Sarkozy.PartV

noncomputable def degree (s : Bool) (i : I) := rowsDeg0 (halfGraph s) i

theorem degree_le : ∀ (s : Bool) (i : I),degree s i ≤ 4 := by decide +kernel

variable {p : ℕ} [Fact p.Prime] {s : Bool}
theorem pivot_density (hp : P3 ≤ p) (w : WeilBound (ZMod p))
    (hn : (injLabellings (ZMod p) (G s)).Nonempty) (i : I) (x : I → ZMod p) (t : ZMod p)
    (hx : (halfLaw hn).weight x≠0) :
    condLaw (halfLaw hn).weight i x t ≤ density (√((p:ℝ)⁻¹)) ((p:ℝ)⁻¹)/p := by
  have pbig : (167*2^40:ℝ)≤p := by exact_mod_cast hp
  have ppos : 0<(p:ℝ) := by linarith
  have rpos := Real.sqrt_pos.mpr ppos
  have sq := Real.sq_sqrt ppos.le
  have big : 10^7 ≤ √(p:ℝ) := (Real.le_sqrt (by norm_num) ppos.le).mpr (by linarith)
  have den : 0<(p:ℝ)-10*√p-295 := by nlinarith only [sq,mul_nonneg (show 0≤√(p:ℝ)-10^7 by linarith) rpos.le,big]
  let d := degree s i
  have hd : nbrCount (halfGraph s) (univ.erase i) i=d := (rowsDeg0_eq_full_nbrCount _ _).symm
  have nI : Fintype.card I=18 := Fintype.card_fin _
  have deg : d≤4 := degree_le s i
  have pw : (2:ℝ)^d≤16 := (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) deg).trans (by norm_num)
  have err : softError (p:ℝ) d ≤ 10*√p+7 := by
    interval_cases d <;> norm_num [softError,gradedA,gradedB] <;> linarith only [rpos.le]
  have den' : (p:ℝ)-10*√p-295 ≤ p-softError p d-2^d*((18:ℝ)-1) := by linarith
  have h := graphWeight_condLaw_le w (halfGraph s) (chart_nonempty hn) i
    (by rw [hd,nI];exact den.trans_le den') x t hx
  rw [hd,nI] at h
  apply h.trans
  apply (div_le_div₀ (by norm_num : (0:ℝ)≤16) pw den den').trans_eq
  rw [density,Real.sqrt_inv]
  have pr : (p:ℝ)*(√(p:ℝ))⁻¹=√(p:ℝ) := by field_simp; linarith only [sq]
  have e : (1-10*(√(p:ℝ))⁻¹-295*(p:ℝ)⁻¹)*p=(p:ℝ)-10*√p-295 := by
    rw [sub_mul,sub_mul,one_mul,mul_assoc,mul_comm ((√(p:ℝ))⁻¹) (p:ℝ),pr,mul_assoc,inv_mul_cancel₀ ppos.ne',mul_one]
  rw [div_div, e]

end Sarkozy.RecordInduction.UpperRepair.DenseMerge
