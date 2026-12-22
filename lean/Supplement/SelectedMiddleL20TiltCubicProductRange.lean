module

public import Supplement.SelectedMiddleL20TiltCubicCenteredVerified
public import Supplement.SelectedMiddleCoherentPureRankStar

/-! Uniform bounds for products of physical core features on the individual-tilt range. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.LinearChamber.ProductRange
open Finset Sarkozy.L20Cap Sarkozy.SpectralC Sarkozy.SpectralC.TwoLabel Sarkozy.SpectralD
open Sarkozy.Cuts Sarkozy.Recentering Sarkozy.PositiveRoots Sarkozy.PositiveRoots.CoherentFrame

variable {p : ℕ}

theorem q_upper (hp : 2 ^ 30 ≤ p) : (p : ℝ)⁻¹ ≤ 1 / 100000000 := by
  have hp : (100000000 : ℝ) ≤ p := by exact_mod_cast (by omega : 100000000 ≤ p)
  simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 100000000) hp

theorem core_density (hp : 2 ^ 30 ≤ p) :
    coreCubeDensity p / 16 ≤ 10001 / 10000 := by
  let q : ℝ := (p : ℝ)⁻¹
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hq : q ≤ 1 / 100000000 := q_upper hp
  have htheta : 1 - 11 * q ≤ (1 - q) * (1 - 3 * q) * (1 - 7 * q) := by
    have h := mul_nonneg (sq_nonneg q) (show 0 ≤ 31 - 21 * q by linarith)
    nlinarith
  have htheta0 : 0 < (1 - q) * (1 - 3 * q) * (1 - 7 * q) := by linarith
  have he : coreCubeDensity p / 16 = 1 / ((1 - q) * (1 - 3 * q) * (1 - 7 * q)) := by
    unfold coreCubeDensity q
    ring
  rw [he, div_le_iff₀ htheta0]
  linarith

theorem private_density (hp : 2 ^ 30 ≤ p) :
    (p : ℝ) / (p - 1) ≤ 10001 / 10000 := by
  have hp : (100000000 : ℝ) ≤ p := by exact_mod_cast (by omega : 100000000 ≤ p)
  rw [div_le_iff₀ (by linarith : (0 : ℝ) < p - 1)]
  linarith

theorem r_upper (hp : 2^30≤p) : rp p≤1/32768 := (small_of_prime hp).2

theorem gradedStarPrice_core_le (hp : 2 ^ 30 ≤ p) {S : Finset (Fin 4)} (hS : S.Nonempty) :
    gradedStarPrice p S.card ≤ coreMeanCap p := by
  have h1 := hS.card_pos
  have h4 : S.card ≤ 4 := card_le_univ S
  have hr := rp_nonneg (p := p)
  have hr1 := r_upper hp
  have hq := rp_sq (p := p)
  unfold coreMeanCap
  interval_cases hc : S.card <;>
    simp only [gradedStarPrice_one, gradedStarPrice_two, gradedStarPrice_three,
      gradedStarPrice_four] <;> nlinarith

theorem entangled_factor_times_r_le (hp : 2 ^ 30 ≤ p) :
    ((p : ℝ) / Real.sqrt (p - 1)) * rp p ≤ 1001 / 1000 := by
  have p2 : (2 : ℝ) ≤ p := by exact_mod_cast (by omega : 2 ≤ p)
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have he : (((p : ℝ) / Real.sqrt (p - 1)) * rp p) ^ 2 = (p : ℝ) / (p - 1) := by
    rw [mul_pow, div_pow, Real.sq_sqrt (by linarith), rp_sq]
    field_simp
  have hb := private_density hp
  nlinarith

theorem variableProductPrice_small (hp : 2 ^ 30 ≤ p) (S T : Finset (Fin 4)) :
    variableProductPrice p S T (coreMeanCap p) (coreMeanCap p) ≤ 101 / 100 := by
  have hr := rp_nonneg (p := p)
  have hr1 := r_upper hp
  have hq := q_upper hp
  have hq0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
  have hc : ((S ∩ T).card : ℝ) ≤ 4 := by exact_mod_cast card_le_univ (S ∩ T)
  have hs : (999 / 1000 : ℝ) ≤ Real.sqrt (1 - 2 * (p : ℝ)⁻¹) := by
    apply (Real.le_sqrt (by norm_num) (by linarith)).mpr
    norm_num
    linarith
  unfold variableProductPrice coreMeanCap
  apply (div_le_iff₀ (by linarith : 0 < Real.sqrt (1 - 2 * (p : ℝ)⁻¹))).mpr
  nlinarith

theorem constantProductPrice_small (hp : 2 ^ 30 ≤ p) (S T : Finset (Fin 4)) :
    constantProductPrice p S T (coreMeanCap p) (coreMeanCap p) (coreMeanCap p) ≤
      if S = T then 1 / 100 else 21 / 10 := by
  have hr := rp_nonneg (p := p)
  have hr1 := r_upper hp
  have hfac := entangled_factor_times_r_le hp
  have hfac0 : 0 ≤ (p : ℝ) / Real.sqrt (p - 1) := by positivity
  have hmul : 0 ≤ ((p : ℝ) / Real.sqrt (p - 1)) * rp p := mul_nonneg hfac0 hr
  have hc : (S.card : ℝ) ≤ 4 := by exact_mod_cast card_le_univ S
  have hi : ((S ∩ T).card : ℝ) ≤ 4 := by exact_mod_cast card_le_univ (S ∩ T)
  unfold constantProductPrice coreMeanCap
  rw [← rp_sq]
  split_ifs with he
  · calc
      _ ≤ ((p : ℝ) / Real.sqrt (p - 1)) * (9 * rp p ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ hfac0
        nlinarith [mul_nonneg (show 0 ≤ 4 - (S.card : ℝ) by linarith) (sq_nonneg (rp p))]
      _ = 9 * (((p : ℝ) / Real.sqrt (p - 1)) * rp p) * rp p := by ring
      _ ≤ 9 * (1001 / 1000 : ℝ) * (1 / 32768) := by gcongr
      _ ≤ _ := by norm_num
  · calc
      _ ≤ ((p : ℝ) / Real.sqrt (p - 1)) * ((201 / 100 : ℝ) * rp p + 9 * rp p ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ hfac0
        nlinarith [mul_nonneg (show 0 ≤ 4 - ((S ∩ T).card : ℝ) by linarith) (sq_nonneg (rp p))]
      _ = (((p : ℝ) / Real.sqrt (p - 1)) * rp p) * ((201 / 100 : ℝ) + 9 * rp p) := by ring
      _ ≤ (1001 / 1000 : ℝ) * ((201 / 100 : ℝ) + 9 * (1 / 32768)) := by gcongr
      _ ≤ _ := by norm_num

theorem core_sqrt_density_small (hp : 2 ^ 30 ≤ p) :
    Real.sqrt (coreCubeDensity p) ≤ 401 / 100 := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by norm_num, ?_⟩
  have h := core_density hp
  nlinarith

theorem residualProductPrice_small (hp : 2 ^ 30 ≤ p) (S T : Finset (Fin 4)) :
    residualProductPrice p S T (coreMeanCap p) (coreMeanCap p) (coreMeanCap p) ≤
      if S = T then 9 else 5 := by
  have hc := constantProductPrice_small hp S T
  have hc0 := constantProductPrice_nonneg (p := p) S T
    (coreMeanCap_nonneg (p := p)) (coreMeanCap_nonneg (p := p)) (coreMeanCap_nonneg (p := p))
  have hv := variableProductPrice_small hp S T
  have hv0 := variableProductPrice_nonneg (p := p) S T
    (coreMeanCap_nonneg (p := p)) (coreMeanCap_nonneg (p := p))
  have hd := core_sqrt_density_small hp
  have hd0 := Real.sqrt_nonneg (coreCubeDensity p)
  have hvs := pow_le_pow_left₀ hv0 hv 2
  have hds := pow_le_pow_left₀ hd0 hd 2
  unfold residualProductPrice productFactor
  by_cases he : S = T
  · simp only [ite_eq_left he] at hc ⊢
    apply Real.sqrt_le_iff.mpr
    refine ⟨by norm_num, ?_⟩
    have hcs := pow_le_pow_left₀ hc0 hc 2
    nlinarith
  · simp only [ite_eq_right he] at hc ⊢
    apply Real.sqrt_le_iff.mpr
    refine ⟨by norm_num, ?_⟩
    have hcs := pow_le_pow_left₀ hc0 hc 2
    nlinarith

variable [Fact p.Prime]

theorem eta_upper (hp : 2 ^ 30 ≤ p) : etaL (ZMod p) ≤ 1 / 2500 := by
  have hq := q_upper hp
  have hr := r_upper hp
  have he : etaL (ZMod p) = 2 * (p : ℝ)⁻¹ + 11 * rp p := by
    unfold etaL rp
    rw [ZMod.card]
    ring
  rw [he]
  linarith

theorem core_starMean_le_cap (hW : Labellings.WeilBound (ZMod p)) (hp : 2 ^ 30 ≤ p)
    {S : Finset (Fin 4)} (hS : S.Nonempty) (c : CoreT (ZMod p)) :
    |starMean S c.val| ≤ coreMeanCap p :=
  (abs_starMean_graded hW hS c.val c.property.1.injOn).trans (gradedStarPrice_core_le hp hS)

variable [Nonempty (CoreT (ZMod p))]

theorem core_reducedStarProduct_norm_9_5 (hW : Labellings.WeilBound (ZMod p))
    (hDLK : Target.FourCycle) (hp3 : p % 4 = 3) (hp : 2 ^ 30 ≤ p)
    (S T : Finset (Fin 4)) (hS : S.Nonempty) (hT : T.Nonempty) (hST : 2 ≤ (S ∪ T).card)
    (F : ZMod p × ZMod p → ℝ)
    (hrow : ∀ u, (fieldLaw p).expect (fun v => F (u, v)) = 0)
    (hcol : ∀ v, (fieldLaw p).expect (fun u => F (u, v)) = 0) :
    nrm coreLaw (fun c : CoreT (ZMod p) => reducedStarProduct S T F c.val) ≤
      (if S = T then 9 else 5) * nrm ((fieldLaw p).product (fieldLaw p)) F := by
  have h := core_reducedStarProduct_norm hDLK hp3 (by omega : 7 < p) S T hS hT hST
    (coreMeanCap_nonneg (p := p)) (coreMeanCap_nonneg (p := p)) (coreMeanCap_nonneg (p := p))
    (core_starMean_le_cap hW hp hS) (core_starMean_le_cap hW hp hT)
    (fun he => core_starMean_le_cap hW hp (symmDiff_nonempty.mpr he)) F hrow hcol
  exact h.trans (mul_le_mul_of_nonneg_right (residualProductPrice_small hp S T) (nrm_nonneg _ _))

theorem coreZProduct_residual_norm (hW : Labellings.WeilBound (ZMod p))
    (hDLK : Target.FourCycle) (hp3 : p % 4 = 3) (hp : 2 ^ 30 ≤ p)
    (S : Finset (Fin 4)) (hS : 2 ≤ S.card) (F : ZMod p × ZMod p → ℝ)
    (hrow : ∀ u, (fieldLaw p).expect (fun v => F (u, v)) = 0)
    (hcol : ∀ v, (fieldLaw p).expect (fun u => F (u, v)) = 0) :
    nrm coreLaw (fun c : CoreT (ZMod p) => coreZProduct S F c.val - coreZExceptional S F) ≤
      22 * nrm ((fieldLaw p).product (fieldLaw p)) F := by
  have hSne : S.Nonempty := card_pos.mp (by omega)
  have hsum : nrm coreLaw (fun c : CoreT (ZMod p) =>
      ∑ T ∈ nonemptySets (Fin 4), sig T * reducedStarProduct S T F c.val) ≤
        79 * nrm ((fieldLaw p).product (fieldLaw p)) F := by
    refine (nrm_sum_le coreLaw (nonemptySets (Fin 4))
      (fun T (c : CoreT (ZMod p)) => sig T * reducedStarProduct S T F c.val)).trans ?_
    calc
      _ ≤ ∑ T ∈ nonemptySets (Fin 4),
          (if S = T then 9 else 5) * nrm ((fieldLaw p).product (fieldLaw p)) F := by
        apply sum_le_sum
        intro T hT
        rw [nrm_smul, abs_coreSign, one_mul]
        exact core_reducedStarProduct_norm_9_5 hW hDLK hp3 hp S T hSne (mem_filter.mp hT).2
          (hS.trans (card_le_card subset_union_left)) F hrow hcol
      _ = _ := by rw [← sum_mul, core_product_cost_sum hSne]
  simp_rw [coreZProduct_residual hSne]
  rw [nrm_smul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Real.sqrt 15)⁻¹)]
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans ?_
  have hs : (19 / 5 : ℝ) ≤ Real.sqrt 15 :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hn : (Real.sqrt 15)⁻¹ * 79 ≤ (22 : ℝ) := by
    rw [mul_comm, ← div_eq_mul_inv, div_le_iff₀ (by positivity : (0 : ℝ) < Real.sqrt 15)]
    linarith
  calc
    _ = ((Real.sqrt 15)⁻¹ * 79) * nrm ((fieldLaw p).product (fieldLaw p)) F := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hn (nrm_nonneg _ _)

theorem coreZProduct_physical_bound
    (hW : Labellings.WeilBound (ZMod p)) (hDLK : Target.FourCycle)
    (hp3 : p % 4 = 3) (hp : 2 ^ 30 ≤ p) (S : Finset (Fin 4)) (hS : 2 ≤ S.card)
    (F : ZMod p × ZMod p → ℝ)
    (hrow : ∀ u, (fieldLaw p).expect (fun v => F (u, v)) = 0)
    (hcol : ∀ v, (fieldLaw p).expect (fun u => F (u, v)) = 0) :
    nrm coreLaw (fun c : CoreT (ZMod p) => ((fieldLaw p).product (fieldLaw p)).expect
      (fun z => (StarMatrix.psi S z.1 c.val / rp p) * coreZKernel c.val z.2 * F z) -
        coreZExceptional S F) ≤ 22 * nrm ((fieldLaw p).product (fieldLaw p)) F := by
  simp_rw [coreZProduct_physical S F hrow]
  exact coreZProduct_residual_norm hW hDLK hp3 hp S hS F hrow hcol

theorem coreZKernel_norm (hW : Labellings.WeilBound (ZMod p))
    (hp3 : p % 4 = 3) (hp : 2 ^ 30 ≤ p) (f : ZMod p → ℝ)
    (hf : (fieldLaw p).expect f = 0) :
    nrm coreLaw (recOp (fieldLaw p) (fun C : CoreT (ZMod p) => coreZKernel C.val) f) ≤
      (1001 / 1000 : ℝ) * nrm (fieldLaw p) f := by
  have p2 : (2 : ℝ) ≤ p := by exact_mod_cast (by omega : 2 ≤ p)
  have he := coreKernel_mean_zero_norm_sq (JointRows.PaleyGauss.chi_neg_one hp3)
    (fun C : CoreT (ZMod p) => coreZKernel C.val) coreZKernel_affine
    (fun C => coreZKernel_mean_zero C.val) f hf
  simp only [ZMod.card] at he
  have hm : coreLaw.expect (fun C : CoreT (ZMod p) =>
      (fieldLaw p).expect (fun z => coreZKernel C.val z ^ 2)) ≤
        (p : ℝ) * (1 + (14 / 15 : ℝ) * etaL (ZMod p)) :=
    coreLaw.expect_le_const (coreZKernel_second_moment_le hW hp3)
  have hη := eta_upper hp
  have hη0 : 0 ≤ etaL (ZMod p) := by unfold etaL; positivity
  have hden := private_density hp
  have hprice : (p : ℝ) * (1 + (14 / 15 : ℝ) * etaL (ZMod p)) / (p - 1) ≤
      (1001 / 1000 : ℝ) ^ 2 := by
    calc
      _ = ((p : ℝ) / (p - 1)) * (1 + (14 / 15 : ℝ) * etaL (ZMod p)) := by ring
      _ ≤ (10001 / 10000 : ℝ) * (1 + (14 / 15 : ℝ) * (1 / 2500)) := by gcongr
      _ ≤ _ := by norm_num
  apply nrm_le_of_sq_le coreLaw (fieldLaw p) (by norm_num : (0 : ℝ) ≤ 1001 / 1000)
  change nrm coreLaw (recOp (FiniteLaw.uniform (ZMod p))
    (fun C : CoreT (ZMod p) => coreZKernel C.val) f) ^ 2 ≤ _
  rw [he]
  change _ * nrm (fieldLaw p) f ^ 2 ≤ _
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact (div_le_div_of_nonneg_right hm (by linarith : (0 : ℝ) ≤ p - 1)).trans hprice

theorem coreZKernel_norm_full (hW : Labellings.WeilBound (ZMod p))
    (hp3 : p % 4 = 3) (hp : 2 ^ 30 ≤ p) (f : ZMod p → ℝ) :
    nrm coreLaw (recOp (fieldLaw p) (fun C : CoreT (ZMod p) => coreZKernel C.val) f) ≤
      (1001 / 1000 : ℝ) * nrm (fieldLaw p) f := by
  have h := coreZKernel_norm hW hp3 hp (center (fieldLaw p) f)
    (expect_center (fieldLaw p) f)
  have he := recOp_center_of_row_mean_zero (fieldLaw p)
    (fun C : CoreT (ZMod p) => coreZKernel C.val)
    (fun C : CoreT (ZMod p) => coreZKernel_mean_zero C.val) f
  rw [he] at h
  exact h.trans (mul_le_mul_of_nonneg_left (nrm_center_le (fieldLaw p) f) (by norm_num))

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.LinearChamber.ProductRange
