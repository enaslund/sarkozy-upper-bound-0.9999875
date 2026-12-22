module

public import Supplement.SelectedMiddleL20Chart
public import Sarkozy.ExtractionK.Compressed

/-! Uniform bounds on the compressed extraction factors on the actual G₆
half-graph of the 16-query chamber. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.ExtractionFactors
open Finset Sarkozy.Extraction Sarkozy.ExtractionK Sarkozy.Labellings Sarkozy.L20Cap
variable {p : ℕ}

theorem rate (hp : 2^24≤ p) : (Real.sqrt p)⁻¹≤ 1/4096 := by
  rw [one_div]
  apply inv_anti₀ (by norm_num)
  apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
  exact_mod_cast hp

theorem error (hp : 2^24≤ p) (v : Fin 6) : coarseError (rowsDeg0 G6 v) p 6≤ 1/1000 := by
  have hd : rowsDeg0 G6 v≤ 2 := (by decide +kernel : ∀ j : Fin 6,rowsDeg0 G6 j≤ 2) v
  have ht := rate hp
  have ht2 := pow_le_pow_left₀ (inv_nonneg.mpr (Real.sqrt_nonneg p)) ht 2
  norm_num [inv_pow,Real.sq_sqrt (Nat.cast_nonneg p)] at ht2
  generalize rowsDeg0 G6 v=k at hd ⊢
  interval_cases k <;> norm_num [coarseError,coarseH] <;> linarith

theorem degree : ∀ v : Fin 6, cmpDeg G6 D20Z v≤ 4 := by decide +kernel

theorem cost_exp (hp : 2^24≤ p) {o : ℝ} (ho : o≤ 76) : Real.exp (cmpGamma p 6 4*o)≤ 2 := by
  have ht := rate hp
  have ht2 := pow_le_pow_left₀ (inv_nonneg.mpr (Real.sqrt_nonneg p)) ht 2
  norm_num [inv_pow,Real.sq_sqrt (Nat.cast_nonneg p)] at ht2
  have hex : cmpGamma p 6 4*o≤ 1/2 :=
    (mul_le_mul_of_nonneg_left ho (cmpGamma_nonneg _ _ _)).trans (by unfold cmpGamma; norm_num; linarith)
  exact (Real.exp_le_exp.mpr hex).trans ((Real.exp_bound_div_one_sub_of_interval
    (by norm_num : (0:ℝ)≤ 1/2) (by norm_num)).trans (by norm_num))

private theorem jsp : cmpJsp G6 D20Z≤ 10000 := by
  have h : ∑ i : Fin 6, ∑ j : Fin 6, (2:ℕ)^(cmpDeg G6 D20Z i+rowsCU G6 D20Z i j+rowsCU G6 D20Z j i)≤ 10000 := by decide +kernel
  unfold cmpJsp; exact_mod_cast h

theorem lambda (hp : 2^24≤ p) : 0≤ cmpLambda0 G6 D20Z p 6 (1/1000) 2 ∧
    cmpLambda0 G6 D20Z p 6 (1/1000) 2≤ 2 := by
  let e (j : Fin 6) := coarseError (rowsDeg0 G6 j) p 6
  have h0 (j) : 0≤ e j := coarseError_nonneg (q:=(p:ℝ)) (by norm_num : (0:ℝ)≤6) (rowsDeg0 G6 j)
  have h1 (j) : e j≤ 1/1000 := error hp j
  have ht := rate hp
  have ht2 := pow_le_pow_left₀ (inv_nonneg.mpr (Real.sqrt_nonneg p)) ht 2
  have hA : (Real.sqrt (p:ℝ))⁻¹^2*cmpJsp G6 D20Z≤ 1/100 := (mul_le_mul_of_nonneg_left jsp
    (sq_nonneg _)).trans (by linarith)
  have hex : Real.exp ((Real.sqrt (p:ℝ))⁻¹^2*cmpJsp G6 D20Z)≤ 100/99 :=
    (Real.exp_le_exp.mpr hA).trans ((Real.exp_bound_div_one_sub_of_interval
      (by norm_num : (0:ℝ)≤ 1/100) (by norm_num)).trans (by norm_num))
  have den0 (j) : 0<1-e j := by linarith [h1 j]
  have hrow0 : 0≤ rowsR G6 p 6 univ := by
    apply prod_nonneg; intro j _
    change 0≤(1+e j)/(1-e j)
    exact div_nonneg (by linarith [h0 j]) (den0 j).le
  have hrow : rowsR G6 p 6 univ ≤ (1001/999)^6 := by
    calc _ ≤ ∏ _j : Fin 6,(1001/999:ℝ) := by
           apply prod_le_prod₀
           · intro j _; change 0≤(1+e j)/(1-e j); exact div_nonneg (by linarith [h0 j]) (den0 j).le
           · intro j _; change (1+e j)/(1-e j)≤ _
             rw [div_le_iff₀ (den0 j)]; linarith [h1 j]
         _ = _ := by rw [prod_const,card_univ,Fintype.card_fin]
  have hd : (999/1000:ℝ)^6≤ ∏ j : Fin 6,(1-e j) := by
    calc _ = ∏ _j : Fin 6,(999/1000:ℝ) := by rw [prod_const,card_univ,Fintype.card_fin]
         _ ≤ _ := prod_le_prod₀ (by intros; norm_num) (fun j _ => by linarith [h1 j])
  have hd0 : 0< ∏ j : Fin 6,(1-e j) := lt_of_lt_of_le (by norm_num : (0:ℝ)<(999/1000)^6) hd
  change 0≤ rowsR G6 p 6 univ^2 * _ / ((1-1/1000)^2*(∏ j,(1-e j))) ∧ _≤ 2
  constructor
  · positivity
  · unfold cmpLambda0
    rw [div_le_iff₀ (by change 0<(1-1/1000:ℝ)^2*(∏ j,(1-e j)); positivity)]
    have ha := mul_le_mul (pow_le_pow_left₀ hrow0 hrow 2) hex (Real.exp_pos _).le (by positivity)
    calc _ ≤ _ := ha
         _ ≤ 2*((1-1/1000:ℝ)^2*(999/1000)^6) := by norm_num
         _ ≤ _ := by gcongr; exact hd

end Sarkozy.RecordInduction.MiddleRoot.L20.ExtractionFactors
