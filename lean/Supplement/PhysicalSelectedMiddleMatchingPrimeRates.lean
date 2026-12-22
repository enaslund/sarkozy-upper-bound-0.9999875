module

public import Supplement.PhysicalSelectedMiddleMatchingPrimeSym
public import Sarkozy.NormBoundsPaper3.MatchSkew

/-! Explicit physical constants for the skew of a two-coordinate sector. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.MatchingStar
open Finset Matrix Sarkozy.NormBoundsPaper3 Sarkozy.MiddleComparison Sarkozy.NormBoundsPaper2 Sarkozy.SignedGram

variable {p : ℕ} [Fact p.Prime]

theorem symM_entry {X : Type} (P : Matrix X X ℝ) (x y : X) : symM P x y=(P x y+P y x)/2 := by
  simp only [symM,Matrix.smul_apply,Matrix.transpose_apply,Matrix.add_apply,smul_eq_mul]
  ring

theorem symM_transpose {X : Type} (P : Matrix X X ℝ) : (symM P)ᵀ=symM P := by
  ext x y
  rw [Matrix.transpose_apply,symM_entry,symM_entry,add_comm]

theorem symM_row {X : Type} [Fintype X] {m : X→ℝ} {P : Matrix X X ℝ}
    (hr : ∀x,∑y,P x y=m x) (hc : ∀y,∑x,P x y=m y) (x : X) : ∑y,symM P x y=m x := by
  simp only [symM_entry,←sum_div,sum_add_distrib,hr,hc]
  ring

theorem symM_nonneg {X : Type} {P : Matrix X X ℝ} (h : ∀ x y,0≤P x y) (x y : X) : 0 ≤ symM P x y := by
  rw [symM_entry]
  exact div_nonneg (add_nonneg (h _ _) (h _ _)) (by norm_num)

theorem symP_centred (hE : (eSet (F:=ZMod p)).Nonempty) (hp : 7≤p) (h3 : p%4=3) :
    CentredNorm (m3 p) (symM (P3 hE)) (symRate p) := by
  have hr := symM_row (P3_row hE hp h3) (P3_col hE hp h3)
  have hc x : (∑y,symM (P3 hE) y x)=m3 p x := by
    simpa only [←Matrix.transpose_apply (symM (P3 hE)) x,symM_transpose] using hr x
  have hd := den_pos (p:=p) (by omega)
  refine centredNorm_of_form (m3_nonneg (by omega)) (symM_nonneg (P3_nonneg hE)) hr hc (by unfold symRate;positivity) fun u v hu hv=>?_
  simpa only [sq] using prime_symmetric_form hE hp h3 u v hu hv

omit [Fact p.Prime] in
theorem prime_rates (hp : 256≤p) : symRate p≤(10/3)/(p:ℝ) ∧ rhoE p≤(3/2)/Real.sqrt p := by
  have hq : (256:ℝ)≤p := by exact_mod_cast hp
  have h0 : (0:ℝ)<p := by linarith
  have hd := den_pos (p:=p) (by omega)
  have hr := Real.sqrt_pos.mpr h0
  have he := Real.sq_sqrt h0.le
  have h16 : (16:ℝ)≤Real.sqrt p := by nlinarith only [he,hq,hr]
  have hl : 16*Real.sqrt p≤p := by nlinarith only [mul_nonneg (sub_nonneg.mpr h16) hr.le,he]
  constructor
  · unfold symRate
    rw [div_le_div_iff₀ hd h0]
    nlinarith only [mul_nonneg (by linarith : 0≤(p:ℝ)-33) h0.le]
  · unfold rhoE
    rw [div_le_div_iff₀ hd hr]
    nlinarith only [he,hl,mul_nonneg (sub_nonneg.mpr hl) h0.le,mul_nonneg (by linarith : 0≤(p:ℝ)-255) h0.le,
      show (p:ℝ)*(Real.sqrt p)^2=(p:ℝ)*p by rw [he]]

end Sarkozy.RecordInduction.Selected.Repair.MatchingStar
