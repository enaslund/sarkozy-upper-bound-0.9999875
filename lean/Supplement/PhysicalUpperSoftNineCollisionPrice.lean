module

public import Supplement.PhysicalUpperSoftNineCollisionGeometry

/-! Uniform numerical collision prices in the DD, DS and SD charts.
At every allowed prime, the nonlinear collision strata and the count
normalization together cost at most one extra unit of 1/p. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars
open Finset Sarkozy.Extraction Sarkozy.ExtractionK Sarkozy.SpectralD Sarkozy.Labellings

theorem half_error {p : ℕ} (hp : 2^47≤p) (k : Fin 3) (i : I) :
    coarseError (degree k i) p 9 ≤ 1/1000000 := by
  apply (coarseError_mono (by norm_num) (degree_le k i)).trans
  rw [coarseError_eq]
  have r := UpperPrime.FE.rate (show 2^46≤p by omega)
  have r2 := pow_le_pow_left₀ (inv_nonneg.mpr (Real.sqrt_nonneg p)) r 2
  norm_num at r r2 ⊢
  linarith

private theorem all_error {p : ℕ} (hp : 2^47≤p) {d : ℕ} (hd : d≤7) :
    coarseError d p 18 ≤ 1/25000 := by
  apply (coarseError_mono (by norm_num) hd).trans
  rw [coarseError_eq]
  have r := UpperPrime.FE.rate (show 2^46≤p by omega)
  have r2 := pow_le_pow_left₀ (inv_nonneg.mpr (Real.sqrt_nonneg p)) r 2
  norm_num at r r2 ⊢
  linarith

theorem natural_price {p : ℕ} (hp : 2^47≤p) (k : Fin 3) (σ : I → I → ℤ) {a : ℕ} (ha : a≤819)
    (degreeBound : ∀ i, degree k i+collisionR σ i≤7) (total : collSum k σ≤a) :
    0 ≤ collisionDnat (halfGraph k) σ p 9 ∧ collisionDnat (halfGraph k) σ p 9 ≤ ((a:ℝ)+1)/p := by
  have hpR : (140737488355328:ℝ)≤p := by exact_mod_cast hp
  have hp0 : 0<(p:ℝ) := by linarith
  have aR : (a:ℝ)≤819 := by exact_mod_cast ha
  have hL : (999999/1000000:ℝ)^9 ≤ collisionLint (halfGraph k) p 9 := by
    calc _ = ∏ _i : I,(999999/1000000:ℝ) := by simp [div_pow]
         _ ≤ _ := prod_le_prod₀ (fun _ _ => by norm_num) fun i _ => by
           change _ ≤ 1-coarseError (degree k i) p 9
           linarith [half_error hp k i]
  have hU : collisionUps (halfGraph k) σ p 9 ≤ (25001/25000:ℝ)^9 := by
    calc _ ≤ ∏ _i : I,(25001/25000:ℝ) := by
           apply prod_le_prod₀
           · intro i _
             exact add_nonneg zero_le_one (coarseError_nonneg (by positivity) _)
           · intro i _
             change 1+coarseError (degree k i+collisionR σ i) p (2*(9:ℝ))≤_
             norm_num only [show 2*(9:ℝ)=18 by norm_num]
             linarith [all_error hp (degreeBound i)]
         _ = _ := by simp [div_pow]
  have hL0 : 0<collisionLint (halfGraph k) p 9 := lt_of_lt_of_le (by norm_num) hL
  have ratio : collisionUps (halfGraph k) σ p 9 / collisionLint (halfGraph k) p 9 ≤ 2001/2000 := by
    apply (div_le_iff₀ hL0).mpr
    norm_num at hU hL
    linarith
  let A := ∑ i,∑ j,collisionA (halfGraph k) σ i j
  have hA : A≤(a:ℝ) := by
    unfold A collisionA
    exact_mod_cast total
  have hA0 : 0≤A := sum_nonneg fun _ _ => sum_nonneg fun _ _ => by unfold collisionA; positivity
  have hd : collisionDeltaPlus (halfGraph k)≤3 := Finset.sup_le fun i _ => degree_le k i
  have hs : Real.sqrt 2^collisionDeltaPlus (halfGraph k)≤8 :=
    ((pow_le_pow_left₀ (Real.sqrt_nonneg _) (by norm_num : Real.sqrt 2≤(2:ℝ)) _).trans
      (pow_le_pow_right₀ (by norm_num) hd)).trans (by norm_num)
  let X := collisionXi (halfGraph k) σ (p:ℝ)
  have hx0 : 0≤X := mul_nonneg (mul_nonneg (by positivity) (inv_nonneg.mpr hp0.le)) hA0
  have hx : X≤6552/(p:ℝ) := by
    calc X ≤ 8*(p:ℝ)⁻¹*819 := mul_le_mul (mul_le_mul_of_nonneg_right hs (inv_nonneg.mpr hp0.le)) (hA.trans aR) hA0 (by positivity)
         _ = _ := by ring
  have hx1 : X≤1 := hx.trans ((div_le_one hp0).mpr (by linarith))
  have hex : Real.exp X-1-X≤(1/10)/(p:ℝ) := by
    apply (exp_remainder_le_square hx0 hx1).trans ((pow_le_pow_left₀ hx0 hx 2).trans _)
    field_simp
    linarith
  have hex0 : 0≤Real.exp X-1-X := by linarith [Real.add_one_le_exp X]
  change 0≤_ * ((p:ℝ)⁻¹*A+(Real.exp X-1-X)) ∧ _* ((p:ℝ)⁻¹*A+(Real.exp X-1-X))≤_
  constructor
  · apply mul_nonneg _ (add_nonneg (mul_nonneg (inv_nonneg.mpr hp0.le) hA0) hex0)
    apply div_nonneg _ hL0.le
    exact prod_nonneg fun _ _ => add_nonneg zero_le_one (coarseError_nonneg (by positivity) _)
  · apply (mul_le_mul ratio (add_le_add (mul_le_mul_of_nonneg_left hA (inv_nonneg.mpr hp0.le)) hex)
        (add_nonneg (mul_nonneg (inv_nonneg.mpr hp0.le) hA0) hex0) (by norm_num)).trans
    field_simp
    linarith

end Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars
