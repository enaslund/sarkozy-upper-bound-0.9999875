module

public import Supplement.SelectedMiddleL21CoverData
public import Sarkozy.MiddlePrimeInputs.StepLower

/-! Uniform analytic factors of the 66 acyclic L21 rectangles. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L21
open Finset Sarkozy.MiddlePrimeInputs Sarkozy.Extraction Sarkozy.ExtractionK

def volume (i : Fin 66) : ℕ :=
  [1,2,2,3,4,6,8,12,16,23,32].getD (row i).exponent 0

theorem volume_sq : ∀ i : Fin 66, 2^(row i).exponent ≤ (volume i)^2 := by decide +kernel

theorem volume_sum : ∑ i : Fin 66,volume i = 495 := by decide +kernel

private theorem exp_upper {x b : ℝ} (hx : x ≤ b) (hb : b < 1) : Real.exp x ≤ 1/(1-b) := by
  apply (Real.exp_le_exp.mpr hx).trans
  rw [le_div_iff₀ (by linarith)]
  calc Real.exp b * (1-b) ≤ Real.exp b * Real.exp (-b) :=
         mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-b)]) (Real.exp_pos b).le
       _ = 1 := by rw [← Real.exp_add]; simp

theorem factors {p : ℕ} (hp : 2^24 ≤ p) :
    cmpLambda0 cut.halfGraph cut.sgn p 6 (TraceMixing.coarseErr p 2 6) 2 * Real.exp (cmpGamma p 6 4 * 64) ≤ 104/100 := by
  let r := (Real.sqrt (p:ℝ))⁻¹
  have hp' : (16777216:ℝ) ≤ p := by exact_mod_cast hp
  have hpos : (0:ℝ) < p := by linarith
  have hr2 : r^2 = (p:ℝ)⁻¹ := by rw [show r = _ from rfl, inv_pow,Real.sq_sqrt hpos.le]
  have hrMax : r ≤ 1/4096 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) ((Real.le_sqrt (by norm_num) hpos.le).mpr (by linarith))
  have hr2Max : r^2 ≤ 1/16777216 := by rw [hr2,one_div]; exact inv_anti₀ (by norm_num) hp'
  let E := TraceMixing.coarseErr p 2 6
  have he : E = r+24*r^2 := by dsimp [E,TraceMixing.coarseErr]; rw [hr2]; norm_num; ring
  have hE : E ≤ 1/4000 := by rw [he]; linarith
  have h₀ : 0 ≤ E := by rw [he]; dsimp [r]; positivity
  let e := fun i : Half => coarseError (rowsDeg0 cut.halfGraph i) p 6
  have H (i : Half) : e i = E := by
    have hd : ∀ j : Half, rowsDeg0 cut.halfGraph j = 2 := by decide +kernel
    dsimp only [e]; rw [hd,he]; dsimp [coarseError,coarseH,r]; norm_num; ring
  have hc : Fintype.card Half = 6 := by decide +kernel
  have lower : (1-1/4000:ℝ)^6 ≤ ∏ i, (1-e i) := by
    rw [← hc,← card_univ,← prod_const]
    exact prod_le_prod₀ (fun _ _ => by norm_num) fun j _ => by linarith [H j]
  let R := rowsR cut.halfGraph p 6 univ
  have ratio (i : Half) : (1+e i)/(1-e i) ≤ (4001/3999:ℝ) := by
    rw [H,div_le_iff₀ (by linarith)]; linarith
  have Rup : R ≤ (4001/3999:ℝ)^6 := by
    change ∏ i, (1+e i)/(1-e i) ≤ _
    rw [← hc,← card_univ,← prod_const]
    exact prod_le_prod₀ (fun j _ => div_nonneg (by linarith [H j]) (by linarith [H j])) fun j _ => ratio j
  have R₀ : 0 ≤ R := by
    change 0 ≤ ∏ i, (1+e i)/(1-e i)
    exact prod_nonneg fun j _ => div_nonneg (by linarith [H j]) (by linarith [H j])
  have js : cmpJsp cut.halfGraph cut.sgn = 2592 := by
    have hn : (∑ i : Half, ∑ j : Half,(2:ℕ)^(cmpDeg cut.halfGraph cut.sgn i+
      rowsCU cut.halfGraph cut.sgn i j+rowsCU cut.halfGraph cut.sgn j i)) = 2592 := by decide +kernel
    unfold cmpJsp; exact_mod_cast hn
  have expJ := exp_upper (x:=r^2*2592) (b:=2592/16777216) (by linarith) (by norm_num)
  have Λ : cmpLambda0 cut.halfGraph cut.sgn p 6 E 2 ≤ 101/100 := by
    change R^2 * Real.exp (r^2*cmpJsp cut.halfGraph cut.sgn) / ((1-E)^2 * ∏ i, (1-e i)) ≤ _
    rw [js,div_le_iff₀ (mul_pos (pow_pos (by linarith : 0 < 1-E) 2) (lt_of_lt_of_le (by norm_num) lower))]
    have num := mul_le_mul (pow_le_pow_left₀ R₀ Rup 2) expJ (Real.exp_pos _).le (by positivity)
    have den := mul_le_mul (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1-1/4000)
      (by linarith : (1-1/4000:ℝ) ≤ 1-E) 2) lower (by norm_num) (sq_nonneg _)
    linarith only [num,den]
  have hγ : cmpGamma p 6 4 ≤ 6*(1/16777216)+(1/4096) := by change 6*r^2+4/4*r ≤ _; linarith
  have hExp := exp_upper (b := (6*(1/16777216)+(1/4096))*64) (by linarith : cmpGamma p 6 4 * 64 ≤ _) (by norm_num)
  exact (mul_le_mul Λ hExp (Real.exp_pos _).le (by norm_num)).trans (by norm_num)

end Sarkozy.RecordInduction.MiddleRoot.L21
