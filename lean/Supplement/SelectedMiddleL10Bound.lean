module

public import Supplement.SelectedMiddleL10Partition
public import Sarkozy.PartVLaws.Labellable

/-! A uniform price for every nonstar of the L10 physical kernel. -/
@[expose] public section

namespace Sarkozy.RecordInduction.MiddleRoot.L10

open Finset Sarkozy.Extraction Sarkozy.ExtractionK Sarkozy.Labellings

private theorem jsp : cmpJsp cut.halfGraph cut.sgn = 52 := by
  have h : (∑ i : Half, ∑ j : Half, (2:ℕ) ^ (cmpDeg cut.halfGraph cut.sgn i +
      rowsCU cut.halfGraph cut.sgn i j + rowsCU cut.halfGraph cut.sgn j i)) = 52 := by decide +kernel
  unfold cmpJsp
  exact_mod_cast h

private theorem exp_upper {x b : ℝ} (hx : x ≤ b) (hb : b < 1) :
    Real.exp x ≤ 1 / (1-b) := by
  apply (Real.exp_le_exp.mpr hx).trans
  rw [le_div_iff₀ (by linarith)]
  calc
    Real.exp b * (1-b) ≤ Real.exp b * Real.exp (-b) :=
      mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-b)]) (Real.exp_pos b).le
    _ = 1 := by rw [← Real.exp_add]; simp

/-- The scalar bound applies throughout the middle range, starting at 2²⁴. -/
theorem nonstarPrice_le {p : ℕ} (hp : 2^24 ≤ p) : nonstarPrice p ≤ (943/100)/(p:ℝ) := by
  let r := (Real.sqrt (p:ℝ))⁻¹
  have hp' : (2:ℝ)^24 ≤ p := by exact_mod_cast hp
  have hpos : (0:ℝ) < p := by linarith
  have hr : 0 ≤ r := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hr2 : r^2 = (p:ℝ)⁻¹ := by rw [show r = _ from rfl, inv_pow,Real.sq_sqrt hpos.le]
  have hrMax : r ≤ 1/4096 := by
    rw [one_div]
    apply inv_anti₀ (by norm_num : (0:ℝ) < 4096)
    apply (Real.le_sqrt (by norm_num) hpos.le).mpr
    linarith
  have hr2Max : r^2 ≤ 1/16777216 := by
    rw [hr2,one_div]
    exact inv_anti₀ (by norm_num) (by linarith)
  let E := TraceMixing.coarseErr p 1 3
  have he : E = 6*r^2 := by
    dsimp [E,TraceMixing.coarseErr]
    rw [hr2]
    ring
  have hE : E ≤ 1/2000000 := by rw [he]; linarith
  have h₀ : 0 ≤ E := by rw [he]; positivity
  let e := fun i : Half => coarseError (rowsDeg0 cut.halfGraph i) p 3
  have H (i : Half) : 0 ≤ e i ∧ e i ≤ E := by
    have hd : ∀ j : Half, rowsDeg0 cut.halfGraph j = 0 ∨ rowsDeg0 cut.halfGraph j = 1 := by decide +kernel
    rcases hd i with h | h <;> dsimp [e,coarseError,coarseH] <;>
      rw [h,he] <;> change _ ∧ _ ≤ 6*r^2 <;> norm_num <;> nlinarith [sq_nonneg r]
  have hc : Fintype.card Half = 3 := by decide +kernel
  have lower : (1-1/2000000:ℝ)^3 ≤ ∏ i, (1-e i) := by
    rw [← hc,← card_univ,← prod_const]
    exact prod_le_prod₀ (fun _ _ => by norm_num) fun j _ => by linarith [(H j).2]
  let R := rowsR cut.halfGraph p 3 univ
  have ratio (i : Half) : (1+e i) / (1-e i) ≤ (2000001/1999999:ℝ) := by
    rw [div_le_iff₀ (by linarith [(H i).2])]
    linarith [(H i).2]
  have Rup : R ≤ (2000001/1999999:ℝ)^3 := by
    change (∏ i, (1+e i)/(1-e i)) ≤ _
    rw [← hc,← card_univ,← prod_const]
    exact prod_le_prod₀ (fun j _ => div_nonneg (by linarith [(H j).1]) (by linarith [(H j).2])) fun j _ => ratio j
  have R₀ : 0 ≤ R := by
    change 0 ≤ ∏ i, (1+e i)/(1-e i)
    exact prod_nonneg fun j _ => div_nonneg (by linarith [(H j).1]) (by linarith [(H j).2])
  have expJ := exp_upper (x := r^2*52) (b := 52/16777216) (by linarith) (by norm_num)
  have Λ : cmpLambda0 cut.halfGraph cut.sgn p 3 E 2 ≤ 100005/100000 := by
    change R^2 * Real.exp (r^2*cmpJsp cut.halfGraph cut.sgn) / ((1-E)^2 * ∏ i, (1-e i)) ≤ _
    rw [jsp,div_le_iff₀ (mul_pos (pow_pos (by linarith : 0 < 1-E) 2) (lt_of_lt_of_le (by norm_num) lower))]
    have num := mul_le_mul (pow_le_pow_left₀ R₀ Rup 2) expJ (Real.exp_pos _).le (by positivity)
    have den := mul_le_mul (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1-1/2000000)
      (by linarith : (1-1/2000000:ℝ) ≤ 1-E) 2) lower (by norm_num) (sq_nonneg _)
    linarith only [num,den]
  let γ := cmpGamma p 3 2
  have hγ : γ ≤ 3*(1/16777216)+(1/2)*(1/4096) := by
    change 3*r^2+2/4*r ≤ _
    linarith
  have e4 : Real.exp (γ*4) ≤ 10006/10000 :=
    (exp_upper (b := (3*(1/16777216)+(1/2)*(1/4096))*4) (by linarith) (by norm_num)).trans (by norm_num)
  have hγ₀ : 0 ≤ γ := by dsimp [γ,cmpGamma]; positivity
  have e3 := (Real.exp_le_exp.mpr (by linarith : γ*3 ≤ γ*4)).trans e4
  have h2 : Real.sqrt 2 ≤ (1415/1000 : ℝ) := (Real.sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩
  have factors : 8*Real.exp (γ*4) + Real.sqrt 2*Real.exp (γ*3) ≤
      (8+1415/1000)*(10006/10000:ℝ) := by
    linarith [mul_le_mul h2 e3 (Real.exp_pos _).le (by norm_num)]
  change r^2 * _ * _ ≤ _
  rw [mul_assoc, div_eq_mul_inv, mul_comm (943/100:ℝ), ← hr2]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg r)
  exact (mul_le_mul Λ factors (by positivity) (by norm_num)).trans (by norm_num)

/-- A uniform bilinear bound for the whole one-layer nonstar contribution. -/
theorem physical_nonstar_le {p : ℕ} [Fact p.Prime] (hp : 2^24 ≤ p)
    (w : WeilBound (ZMod p))
    (hne : (injLabellings (ZMod p) cut.halfGraph).Nonempty) (f g : (Half → ZMod p) → ℝ) :
    let μ := graphLaw cut.halfGraph hne
    |μ.expect (fun x => f x * μ.expect (fun y => SpectralD.Cx.nsKer cut x y * g y))| ≤
      ((943/100)/(p:ℝ)) * Real.sqrt (μ.expect (fun x => f x^2)) * Real.sqrt (μ.expect (fun y => g y^2)) :=
  (physical_nonstar hp w hne f g).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (nonstarPrice_le hp) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))

/-- Every physical half used in this bound admits an injective labelling. -/
theorem half_nonempty {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) (w : WeilBound (ZMod p)) :
    (injLabellings (ZMod p) cut.halfGraph).Nonempty := by
  apply PartVLaws.injLabellings_nonempty_of_degree w _ (D := 1) (by decide +kernel)
  intro t ht
  rw [ZMod.card,show Fintype.card cut.cut.Half = 3 by decide +kernel]
  have h : (7:ℝ) ≤ p := by exact_mod_cast hp
  interval_cases t <;> norm_num [softError,gradedA,gradedB] <;> linarith

/-- The L10 nonstar contribution at the published middle primes from Weil alone. -/
theorem physical_bound_of_weil {p : ℕ} [Fact p.Prime] (hp : 2^24 ≤ p) (w : WeilBound (ZMod p))
    (f g : (Half → ZMod p) → ℝ) :
    let μ := graphLaw cut.halfGraph (half_nonempty (by omega) w)
    |μ.expect (fun x => f x * μ.expect (fun y => SpectralD.Cx.nsKer cut x y * g y))| ≤
      ((943/100)/(p:ℝ)) * Real.sqrt (μ.expect (fun x => f x^2)) * Real.sqrt (μ.expect (fun y => g y^2)) :=
  physical_nonstar_le hp w _ f g

end Sarkozy.RecordInduction.MiddleRoot.L10
