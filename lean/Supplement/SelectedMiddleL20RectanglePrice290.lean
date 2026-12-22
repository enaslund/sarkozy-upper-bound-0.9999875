module

public import Supplement.SelectedMiddleL20RectangleLedger

/-! At the bottom of the middle range the extraction ratios are larger than at
the tail anchor. The same 42 kernel-checked records still cost at most 290/p. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Protected.Features.Schur.SmallRectangle
open Finset Sarkozy.Labellings Sarkozy.Extraction Sarkozy.ExtractionK Sarkozy.L20Cap
open RectangleCertificate (ClassDatum smallCounts datum record exponent records_small records_exponent records_size
  special_m_small special_rho_small rationalPrice rationalPrice_sum sqrt_exponent_le_price partition recordOf)

private noncomputable def anchor : ℝ := 2 ^ 24

private theorem anchor_pos : 0 < anchor := by norm_num [anchor]

private theorem sqrt_anchor : Real.sqrt anchor = 4096 := by
  rw [show anchor = (4096 : ℝ) ^ 2 by norm_num [anchor], Real.sqrt_sq_eq_abs]
  norm_num

private theorem coarse_error_small (s n : ℕ) (hs : s ≤ 2) (hn : n ≤ 12) :
    coarseError s anchor n ≤ (1 / 4000 : ℝ) := by
  have hn' : (n : ℝ) ≤ 12 := by exact_mod_cast hn
  interval_cases s <;> norm_num [coarseError, coarseH, sqrt_anchor] <;> linarith

private theorem ehat_small : leafEhat G6 anchor 6 ≤ (1 / 4000 : ℝ) := by
  rw [leafEhat, RectangleCertificate.half_max_degree]
  exact coarse_error_small 2 6 (by decide) (by decide)

private theorem ehat_lt_one : leafEhat G6 anchor 6 < 1 := ehat_small.trans_lt (by norm_num)

private theorem fm_small (s : ℕ) (hs : s ≤ 2) :
    leafFm G6 D20Z anchor 6 (leafEhat G6 anchor 6) s ≤ (1004 / 1000 : ℝ) := by
  have he := coarse_error_small s 6 hs (by decide)
  have hS := special_m_small s
  have hpow : (2 : ℝ) ^ s ≤ 4 :=
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hs).trans_eq (by norm_num)
  have hmul : (2 : ℝ) ^ s * leafS G6 D20Z (weightM G6 D20Z) s ≤ 4 * 24 :=
    mul_le_mul hpow hS (leafS_nonneg G6 D20Z _ (weightM_nonneg G6 D20Z) s) (by norm_num)
  unfold leafFm
  rw [div_le_iff₀ (by linarith [ehat_small] : 0 < 1 - leafEhat G6 anchor 6), sqrt_anchor]
  norm_num only [show (4096 : ℝ)⁻¹ ^ 2 = 1 / 16777216 by norm_num]
  nlinarith [ehat_small]

private theorem frho_small (s : ℕ) (hs : s ≤ 2) :
    leafFrho G6 D20Z anchor 6 (leafEhat G6 anchor 6) s ≤ (1004 / 1000 : ℝ) := by
  have he := coarse_error_small s 12 hs (by decide)
  have hS := special_rho_small s
  have hpow : (2 : ℝ) ^ s ≤ 4 :=
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hs).trans_eq (by norm_num)
  have hmul : (2 : ℝ) ^ s * leafS G6 D20Z (weightRho G6 D20Z) s ≤ 4 * 96 :=
    mul_le_mul hpow hS (leafS_nonneg G6 D20Z _ (weightRho_nonneg G6 D20Z) s) (by norm_num)
  unfold leafFrho
  rw [div_le_iff₀ (by linarith [ehat_small] : 0 < 1 - leafEhat G6 anchor 6), sqrt_anchor]
  norm_num only [show (4096 : ℝ)⁻¹ ^ 2 = 1 / 16777216 by norm_num]
  change 1 + coarseError s anchor 12 + _ ≤ _
  nlinarith [ehat_small]

private theorem rows_ratio_small : rowsR G6 anchor 6 univ ≤ (1004 / 1000 : ℝ) := by
  unfold rowsR
  calc
    _ ≤ ∏ _i : Fin 6, (10006 / 10000 : ℝ) := by
      apply prod_le_prod₀
      · intro i _
        have he := coarse_error_small (rowsDeg0 G6 i) 6 (RectangleCertificate.half_degree i) (by decide)
        have h0 := coarseError_nonneg (q := anchor) (by norm_num : (0 : ℝ) ≤ 6)
          (rowsDeg0 G6 i)
        norm_num only [Nat.cast_ofNat] at he ⊢
        exact div_nonneg (by linarith) (by linarith)
      · intro i _
        have he := coarse_error_small (rowsDeg0 G6 i) 6 (RectangleCertificate.half_degree i) (by decide)
        norm_num only [Nat.cast_ofNat] at he ⊢
        rw [div_le_iff₀ (by linarith : 0 < 1 - coarseError (rowsDeg0 G6 i) anchor 6)]
        linarith
    _ ≤ _ := by norm_num

private theorem coefficient_prefactor :
    (1004 / 1000 : ℝ) ^ 6 / (1 - leafEhat G6 anchor 6) ^ 2 ≤ 103 / 100 := by
  have hd : 0 < 1 - leafEhat G6 anchor 6 := by linarith [ehat_small]
  rw [div_le_iff₀ (sq_pos_of_pos hd)]
  nlinarith [ehat_small, sq_nonneg (leafEhat G6 anchor 6)]

private theorem product_small (c : ClassDatum) (R : LeafRecordData (Fin 6)) (hs : smallCounts c R) :
    leafProd G6 D20Z anchor 6 (leafEhat G6 anchor 6) (Ex8 \ (c.1 ∪ c.2))
      (witV R.w) (witW R.w) R.Cx R.Cz R.ordX R.ordZ ≤ (1004 / 1000 : ℝ) ^ 8 := by
  obtain ⟨h1, h2, h3, h4, hcard⟩ := hs
  let fm := leafFm G6 D20Z anchor 6 (leafEhat G6 anchor 6)
  let fr := leafFrho G6 D20Z anchor 6 (leafEhat G6 anchor 6)
  let Fr := Ex8 \ (c.1 ∪ c.2)
  have b1 : (∏ u ∈ univ \ (witV R.w ∪ R.Cx), fm (intS G6 R.ordX Fr u)) ≤
      (1004 / 1000 : ℝ) ^ (univ \ (witV R.w ∪ R.Cx)).card := by
    rw [← prod_const]
    exact prod_le_prod₀ (fun u _ => leafFm_nonneg G6 D20Z ehat_lt_one _)
      (fun u hu => fm_small _ (h1 u hu))
  have b2 : (∏ b ∈ R.Cz, fr (coverRowS G6 R.Cz R.ordZ (Fr.filter fun e => e.2 ∈ R.Cz) b)) ≤
      (1004 / 1000 : ℝ) ^ R.Cz.card := by
    rw [← prod_const]
    exact prod_le_prod₀ (fun b _ => leafFrho_nonneg G6 D20Z ehat_lt_one _)
      (fun b hb => frho_small _ (h2 b hb))
  have b3 : (∏ u ∈ univ \ (witW R.w ∪ R.Cz), fm (intS G6 R.ordZ (Fr.image Prod.swap) u)) ≤
      (1004 / 1000 : ℝ) ^ (univ \ (witW R.w ∪ R.Cz)).card := by
    rw [← prod_const]
    exact prod_le_prod₀ (fun u _ => leafFm_nonneg G6 D20Z ehat_lt_one _)
      (fun u hu => fm_small _ (h3 u hu))
  have b4 : (∏ b ∈ R.Cx, fr (coverRowS G6 R.Cx R.ordX
      ((Fr.image Prod.swap).filter fun e => e.2 ∈ R.Cx) b)) ≤
      (1004 / 1000 : ℝ) ^ R.Cx.card := by
    rw [← prod_const]
    exact prod_le_prod₀ (fun b _ => leafFrho_nonneg G6 D20Z ehat_lt_one _)
      (fun b hb => frho_small _ (h4 b hb))
  have p2 : 0 ≤ ∏ b ∈ R.Cz, fr (coverRowS G6 R.Cz R.ordZ
      (Fr.filter fun e => e.2 ∈ R.Cz) b) :=
    prod_nonneg fun b _ => leafFrho_nonneg G6 D20Z ehat_lt_one _
  have p3 : 0 ≤ ∏ u ∈ univ \ (witW R.w ∪ R.Cz),
      fm (intS G6 R.ordZ (Fr.image Prod.swap) u) :=
    prod_nonneg fun u _ => leafFm_nonneg G6 D20Z ehat_lt_one _
  have p4 : 0 ≤ ∏ b ∈ R.Cx, fr (coverRowS G6 R.Cx R.ordX
      ((Fr.image Prod.swap).filter fun e => e.2 ∈ R.Cx) b) :=
    prod_nonneg fun b _ => leafFrho_nonneg G6 D20Z ehat_lt_one _
  have hb := mul_le_mul (mul_le_mul (mul_le_mul b1 b2 p2 (by positivity)) b3 p3
    (by positivity)) b4 p4 (by positivity)
  simp only [← pow_add, hcard] at hb
  exact hb

private theorem coefficient_small (i : Fin 42) :
    leafCoef G6 D20Z anchor 6 Ex8 (datum i) (record i) ≤
      (103 / 100 : ℝ) * Real.sqrt (2 ^ exponent i) := by
  have hp := product_small (datum i) (record i) (records_small i)
  have hs : Real.sqrt ((2 : ℝ) ^ exponent i *
      leafProd G6 D20Z anchor 6 (leafEhat G6 anchor 6) (Ex8 \ ((datum i).1 ∪ (datum i).2))
        (witV (record i).w) (witW (record i).w) (record i).Cx (record i).Cz
        (record i).ordX (record i).ordZ) ≤
      Real.sqrt (2 ^ exponent i) * (1004 / 1000 : ℝ) ^ 4 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul]
    exact mul_le_mul_of_nonneg_left hp (by positivity)
  have hR0 : 0 ≤ rowsR G6 anchor 6 univ := (by norm_num : (0 : ℝ) ≤ 1).trans
    (rowsR_univ_ge_one G6 (fun j => (coarseError_le_leafEhat G6 anchor 6 j).trans_lt ehat_lt_one))
  have hR2 := pow_le_pow_left₀ hR0 rows_ratio_small 2
  unfold leafCoef
  rw [records_exponent]
  conv_lhs => arg 2; rw [records_size]
  calc
    _ ≤ (Real.sqrt (2 ^ exponent i) * (1004 / 1000 : ℝ) ^ 4) *
        (1004 / 1000 : ℝ) ^ 2 / (1 - leafEhat G6 anchor 6) ^ 2 := by
      exact div_le_div_of_nonneg_right (mul_le_mul hs hR2 (sq_nonneg _) (by positivity))
        (sq_nonneg _)
    _ = Real.sqrt (2 ^ exponent i) *
        ((1004 / 1000 : ℝ) ^ 6 / (1 - leafEhat G6 anchor 6) ^ 2) := by ring
    _ ≤ _ := by
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left coefficient_prefactor
        (Real.sqrt_nonneg ((2 : ℝ) ^ exponent i))

private theorem coefficient_sum :
    ∑ i, leafCoef G6 D20Z anchor 6 Ex8 (datum i) (record i) ≤ (290 : ℝ) := by
  calc
    _ ≤ ∑ i, (103 / 100 : ℝ) * (rationalPrice i : ℝ) := by
      apply sum_le_sum
      intro i _
      exact (coefficient_small i).trans (mul_le_mul_of_nonneg_left (sqrt_exponent_le_price i)
        (by norm_num))
    _ = (103 / 100 : ℝ) * (6998 / 25) := by
      rw [← mul_sum, ← Rat.cast_sum, rationalPrice_sum]
      norm_num
    _ ≤ _ := by norm_num

theorem nonstar_290 {p : ℕ} (hp : 2^24≤p) : nonstarPrice p ≤ 290*(p:ℝ)⁻¹ := by
  have ha : anchor≤(p:ℝ) := by unfold anchor; exact_mod_cast hp
  unfold nonstarPrice
  rw [RectangleCertificate.partition, sum_image (fun _ _ _ _ h => RectangleCertificate.data_injective h)]
  simp_rw [RectangleCertificate.recordOf_datum, records_size]
  rw [←mul_sum, inv_pow,Real.sq_sqrt (Nat.cast_nonneg p)]
  apply le_trans (mul_le_mul_of_nonneg_left (le_trans (sum_le_sum (fun i _ =>
    leafCoef_anti G6 D20Z anchor_pos ha ehat_lt_one Ex8 (datum i) (record i))) coefficient_sum) (by positivity))
  exact le_of_eq (mul_comm _ _)

end Sarkozy.RecordInduction.MiddleRoot.L20.Protected.Features.Schur.SmallRectangle
