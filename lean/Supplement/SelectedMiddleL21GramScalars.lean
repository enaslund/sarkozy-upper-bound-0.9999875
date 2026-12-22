module

public import Supplement.SelectedMiddleL21Scalars
public import Sarkozy.MiddlePrimeInputs.RouteRplus

/-! Bounds for the diagonal and overlapping rows of the finite L21 star
Gram model. The error variable is the actual inverse square root of the prime. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L21.Phase
open Finset Sarkozy.SpectralC Sarkozy.SpectralD Sarkozy.SpectralD.Cx

variable {p : ℕ}
noncomputable abbrev err (p : ℕ) (t : ℕ) := TraceMixing.coarseErr p t 6

theorem radius (hp : 2^24 ≤ p) :
    0 < rp p ∧ rp p ≤ 1/4096 ∧ (rp p)^2 = (p:ℝ)⁻¹ ∧ (rp p)^2 ≤ rp p/4096 := by
  have hP : (16777216:ℝ) ≤ p := by exact_mod_cast hp
  have h0 : (0:ℝ)<p := by linarith only [hP]
  have hs : (4096:ℝ) ≤ Real.sqrt p := (Real.le_sqrt (by norm_num) h0.le).mpr (by linarith only [hP])
  have ha : 0 < rp p := inv_pos.mpr (Real.sqrt_pos.mpr h0)
  have hb : rp p ≤ 1/4096 := by rw [one_div]; exact inv_anti₀ (by norm_num) hs
  refine ⟨ha,hb,?_,?_⟩
  · unfold rp; rw [inv_pow,Real.sq_sqrt h0.le]
  · nlinarith only [mul_le_mul_of_nonneg_left hb ha.le]

theorem errors (hp : 2^24 ≤ p) :
    0 ≤ err p 2 ∧ err p 2 ≤ (11/10)*rp p ∧ ∀ t ≤ 4, 0≤err p t ∧ err p t ≤ 18*rp p := by
  obtain ⟨h0,_,hs,hq⟩ := radius hp
  have hP : (0:ℝ)<p := by exact_mod_cast (show 0<p by omega)
  have e2 : err p 2 = rp p +24*rp p^2 := by
    unfold err TraceMixing.coarseErr; rw [hs]; norm_num [rp]; ring
  have e4 : err p 4 = 17*rp p+96*rp p^2 := by
    unfold err TraceMixing.coarseErr; rw [hs]; norm_num [rp]; ring
  refine ⟨TraceMixing.coarseErr_nonneg hP 2 6,by rw [e2]; linarith only [hq,h0],fun t ht =>
    ⟨TraceMixing.coarseErr_nonneg hP t 6,(TraceMixing.coarseErr_mono hP ht le_rfl).trans ?_⟩⟩
  change err p 4 ≤ _
  rw [e4]; linarith only [hq,h0]

private theorem ars {r e u : ℝ} (hr : 0≤r) (hrm : r≤1/4096)
    (he : 0≤e) (hem : e≤11/10*r) (hu : 0≤u) (hum : u≤18*r) :
    0 < 1-e ∧ e/(1-e) ≤ 5/4*r ∧
    (1+u)/((1-e)*(1-e)) ≤ 1+21*r ∧ 1-(1-u)/((1+e)*(1+e)) ≤ 21*r := by
  have hden : 0 < 1-e := by linarith only [hrm,hem]
  have hq : r*r ≤ r/4096 := by linarith only [mul_le_mul_of_nonneg_left hrm hr]
  have hn : (1-e)*(1-e) ≥ 1-(22/10)*r := by nlinarith only [hem,sq_nonneg e]
  have hp : (1+e)*(1+e) ≤ 1+(23/10)*r := by
    have he' : e ≤ 1/1000 := by linarith only [hem,hrm]
    nlinarith only [mul_le_mul_of_nonneg_right he' he,hem]
  refine ⟨hden,?_,?_,?_⟩
  · rw [div_le_iff₀ hden]
    nlinarith only [mul_le_mul_of_nonneg_left hem hr,hq,hem,hr]
  · rw [div_le_iff₀ (mul_pos hden hden)]
    nlinarith only [mul_le_mul_of_nonneg_left hn (show 0≤1+21*r by linarith only [hr]),hu,hum,hq,hr]
  · rw [sub_le_iff_le_add,← sub_le_iff_le_add',le_div_iff₀ (mul_pos (by linarith only [he]) (by linarith only [he]))]
    have hpos : 1≤(1+e)*(1+e) := by nlinarith only [he,sq_nonneg e]
    nlinarith only [hp,mul_le_mul_of_nonneg_left hpos hr,hum,hr]

theorem entry_prices {r e u A B : ℝ} (hr : 0≤r) (hrm : r≤1/4096)
    (he : 0≤e) (hem : e≤11/10*r) (hu : 0≤u) (hum : u≤18*r)
    (ha : 1≤A) (ham : A≤1+56*r) (hb : 1≤B) (hbm : B≤1+56*r) :
    0≤devConst A e ∧ devConst A e ≤ 58*r ∧
    4*e/(1-e) ≤ 5*r ∧
    max ((1+u)/((1-e)*(1-e))-1) (1-(1-u)/((1+e)*(1+e))) ≤ 21*r ∧
    4*(A-1)^2/(1-e) ≤ 4*r ∧
    (1+u)/((1-e)*(1-e))*((A-1)+(B-1)+(A-1)*(B-1)) ≤ 116*r := by
  obtain ⟨hd,hd',hu',hl'⟩ := ars hr hrm he hem hu hum
  have hr2 : r*r ≤ r/4096 := by linarith only [mul_le_mul_of_nonneg_left hrm hr]
  have ht : 0 ≤ A-1 := sub_nonneg.mpr ha
  have ht' : 0 ≤ B-1 := sub_nonneg.mpr hb
  have h1 : A-1 ≤ 56*r := by linarith only [ham]
  have h2 : B-1 ≤ 56*r := by linarith only [hbm]
  have ha' : 1≤(1+e)*A := one_mul (1:ℝ) ▸ mul_le_mul (by linarith only [he]) ha zero_le_one (by linarith only [he])
  have hAE : (1+e)*A ≤ 1+58*r := by
    have h := mul_le_mul (by linarith only [hem] : 1+e≤1+11/10*r) ham (by linarith only [ha]) (by linarith only [hr])
    nlinarith only [h,hr2,hr]
  unfold devConst
  refine ⟨le_max_of_le_left ?_,max_le ?_ ?_,?_,max_le ?_ hl',?_,?_⟩
  · rw [sub_nonneg,le_div_iff₀ hd]; linarith only [he,ha]
  · rw [sub_le_iff_le_add,div_le_iff₀ hd]
    nlinarith only [ham,hem,mul_le_mul_of_nonneg_left hem hr,hr2,hr]
  · rw [sub_le_iff_le_add,← sub_le_iff_le_add',le_div_iff₀ (by linarith only [ha'])]
    nlinarith only [hAE,mul_le_mul_of_nonneg_left ha' hr]
  · rw [mul_div_assoc]; linarith only [hd']
  · linarith only [hu']
  · rw [div_le_iff₀ hd]
    nlinarith only [mul_le_mul h1 h1 ht (by linarith only [hr]),mul_le_mul_of_nonneg_left hem hr,hr2,hr]
  · have hv : (A-1)+(B-1)+(A-1)*(B-1) ≤ 113*r := by
      nlinarith only [h1,h2,mul_le_mul h1 h2 ht' (by linarith only [hr]),hr2,hr]
    have h := mul_le_mul hu' hv (by positivity) (by linarith only [hr])
    nlinarith only [h,hr2,hr]

end Sarkozy.RecordInduction.MiddleRoot.L21.Phase
