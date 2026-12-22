module

public import Supplement.SelectedUpperRowDoubleReflection
public import Supplement.SelectedUpperRowDoubleRemainder
public import Supplement.SelectedUpperRowDoubleRestriction
public import Supplement.SelectedUpperRowDoubleCollision

/-! The normalized finite-law six-by-six operator at every selected ordinary matching-field price. -/
@[expose] public section

open scoped BigOperators
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.DoubleE

open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.JointRows
  Sarkozy.ExtractionK Sarkozy.Labellings Sarkozy.Peyre Sarkozy.PartV Sarkozy.UpperRecords

variable {p : ℕ} [Fact p.Prime]

private theorem error_price {r : ℝ} (hr0 : 0≤r) (hr : r≤1/10000000) :
    RowsA.cconst (21*r) ((rho:ℝ)*r+r^2) (3390*r^2) (21*r) ≤ 4199*r^2 := by
  have hρ : (rho:ℝ) ≤ 8 := by norm_num [rho]
  have hA : (rho:ℝ)*r+r^2 ≤ 9*r := by
    nlinarith only [mul_le_mul_of_nonneg_right hρ hr0,mul_le_mul_of_nonneg_right hr hr0,hr0]
  have hε : 21*r ≤ 1/1000 := by linarith
  have hd : 0<1-21*r := by linarith
  have h1 : (21*r*((rho:ℝ)*r+r^2)+3390*r^2)/(1-21*r) ≤ 3600*r^2 := by
    rw [div_le_iff₀ hd]
    have h := mul_le_mul_of_nonneg_left hA (show 0≤21*r by positivity)
    have h' := mul_le_mul_of_nonneg_left hε (show 0≤3600*r^2 by positivity)
    nlinarith only [h,h',sq_nonneg r]
  have h2 : (21*r)^2/(1-21*r)^2 ≤ 450*r^2 := by
    rw [div_le_iff₀ (pow_pos hd _)]
    have hden := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1-1/1000)
      (by linarith : 1-1/1000≤1-21*r) 2
    nlinarith only [mul_le_mul_of_nonneg_right hden (sq_nonneg r),sq_nonneg r]
  unfold RowsA.cconst
  linarith [sq_nonneg r]

theorem model (k : Fin 310) (hp : (bandOf k).1 ≤ p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (four : Extraction.FourCycleBound p)
    (M : Finset (ZMod p)) (hM : M.card ≤ 6) (μ : FiniteLaw (Fin 6 → ZMod p))
    (hμ : ∀ x, μ.weight x = if x ∈ tuples M then ((tuples M).card:ℝ)⁻¹ else 0) :
    let K := Coll.rawKer (F:=ZMod p) sign
    FormBound μ (foldCov μ (fun x y => K x y/kf μ K (fun _ => 1) (fun _ => 1)))
      ((((entry k).prices true .E).cF:ℝ)*(√(p:ℝ))⁻¹) := by
  intro K
  let r := (√(p:ℝ))⁻¹
  let s := (rho:ℝ)*r+r^2
  have hp0 := (band_prices k).1.trans hp
  have hr : r≤1/10000000 := RowFoldE.inv_sqrt_le hp0
  have hr0 : 0≤r := by dsimp [r]; positivity
  have hs0 : 0 ≤ s := add_nonneg (mul_nonneg (by norm_num [rho]) hr0) (sq_nonneg _)
  obtain ⟨hz,hl⟩ := first_moments hp0 h3 W M hM μ hμ
  have hh : nrm μ (cen μ (kone' μ K))≤21*r := by
    have heq : cen μ (kone' μ K) = cen μ (fun x => kone' μ K x-1) := by
      funext x
      simp only [cen,FiniteLaw.expect_sub,FiniteLaw.expect_const]
      ring
    rw [heq]
    exact (RowsA.nrm_cen_le _ _).trans (second_raw hp0 h3 W M hM μ hμ)
  have hstar := restricted hp0 h3 M hM μ hμ
  have hns := nonstar hp0 W four M hM μ hμ
  have hc := collision hp0 W M hM μ hμ
  have heq : foldCov μ (fun x y => K x y/kf μ K (fun _ => 1) (fun _ => 1)) = RowsA.chartKernel μ K := by
    funext x y
    simp only [foldCov,RowsA.chartKernel,RowsA.dens1,RowsA.dens2,RowsA.mass,kone,kone',
      ←mul_div_assoc,←sum_div]
  rw [heq]
  intro f g
  have he := RowsA.row_error_bound μ K (Coll.starKer sign) (Coll.nsKer sign) (pinKer sign)
    (fun x y _ _ => Coll.rawKer_expansion sign x y) hz (by change 21*r<1; linarith)
    hs0 hstar hns hc (N:=3390*r^2) (by dsimp only [r]; linarith) hl hh f g
  have ht := hstar (cen μ f) (cen μ g) (expect_cen μ f) (expect_cen μ g)
  have hm := mul_le_mul_of_nonneg_left
    (mul_le_mul (RowsA.nrm_cen_le μ f) (RowsA.nrm_cen_le μ g)
      (FiveType.nrm_nonneg _ _) (FiveType.nrm_nonneg _ _)) hs0
  let B := kf μ (Coll.starKer sign) (cen μ f) (cen μ g)
  let A := kf μ (RowsA.chartKernel μ K) f g
  have hAB : |A| ≤ |A-B|+|B| := by simpa only [sub_add_cancel] using abs_add_le (A-B) B
  have hcst := error_price hr0 hr
  have hnum : RowsA.cconst (21*r) s (3390*r^2) (21*r)+s ≤ (((entry k).prices true .E).cF:ℝ)*r := by
    apply le_trans _ (price k hp)
    dsimp only [s]
    linarith
  have hfin := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnum (FiveType.nrm_nonneg μ f))
    (FiveType.nrm_nonneg μ g)
  change |A-B| ≤ RowsA.cconst (21*r) s (3390*r^2) (21*r)*nrm μ f*nrm μ g at he
  change |B| ≤ s*nrm μ (cen μ f)*nrm μ (cen μ g) at ht
  change |A| ≤ _
  nlinarith only [he,ht,hm,hAB,hfin]

end Sarkozy.RecordInduction.UpperPrime.JointRows.DoubleE
