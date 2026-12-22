module

public import Supplement.SelectedUpperFEGeometry

/-! A uniform nonstar operator allowance at FE22's selected upper primes. -/
@[expose] public section

namespace Sarkozy.RecordInduction.UpperPrime.FE

open Finset Sarkozy.Labellings Sarkozy.Extraction Sarkozy.ExtractionK Sarkozy.SpectralD

variable {p : ℕ}

theorem exp_small {x : ℝ} (hx : x ≤ 1/100) : Real.exp x ≤ 100/99 :=
  (Real.exp_le_exp.mpr hx).trans ((Real.exp_bound_div_one_sub_of_interval
    (by norm_num : (0:ℝ) ≤ 1/100) (by norm_num)).trans (by norm_num))

theorem lambda (hp : 2^46 ≤ p) : cmpLambda0 D.halfGraph D.sgn p 9 (1/1000) 2 ≤ 11/10 := by
  have he := count_error hp
  have hR : rowsR D.halfGraph p 9 univ ≤ (1001/999 : ℝ)^9 := by
    calc _ ≤ ∏ _i : D.cut.Half, (1001/999 : ℝ) := by
          apply prod_le_prod₀
          · intro i _
            norm_num only [Nat.cast_ofNat]
            exact div_nonneg (by linarith [coarseError_nonneg (q := (p:ℝ)) (by norm_num : (0:ℝ) ≤ 9) (rowsDeg0 D.halfGraph i)]) (by linarith [he i])
          · intro i _
            norm_num only [Nat.cast_ofNat]
            apply (div_le_iff₀ (by linarith [he i])).mpr
            linarith [he i]
      _ = _ := by rw [prod_const,card_univ,half_card]
  have hP : (999/1000 : ℝ)^9 ≤ ∏ i : D.cut.Half, (1-coarseError (rowsDeg0 D.halfGraph i) p 9) := by
    calc _ = ∏ _i : D.cut.Half, (999/1000 : ℝ) := by rw [prod_const,card_univ,half_card]
         _ ≤ _ := prod_le_prod₀ (fun _ _ => by norm_num) (fun i _ => by linarith [he i])
  have hr := pow_le_pow_left₀ (inv_nonneg.mpr (Real.sqrt_nonneg p)) (rate hp) 2
  have hJ := mul_le_mul_of_nonneg_left jsp (sq_nonneg ((Real.sqrt (p:ℝ))⁻¹))
  have hE := exp_small (x := (Real.sqrt (p:ℝ))⁻¹^2 * cmpJsp D.halfGraph D.sgn) (by linarith)
  have hR0 := rowsR_univ_ge_one (q:=(p:ℝ)) (n:=9) D.halfGraph (fun i => (he i).trans_lt (by norm_num))
  have hnum := mul_le_mul (pow_le_pow_left₀ (zero_le_one.trans hR0) hR 2) hE
    (Real.exp_pos _).le (sq_nonneg _)
  have hden := mul_le_mul_of_nonneg_left hP (sq_nonneg (1-(1/1000:ℝ)))
  unfold cmpLambda0
  norm_num only [Nat.cast_ofNat] at hden ⊢
  apply (div_le_iff₀ (lt_of_lt_of_le (by norm_num) hden)).mpr
  norm_num at hnum hden ⊢
  linarith

private theorem occ_exp (hp : 2^46 ≤ p) (V W : Finset D.cut.Half) :
    Real.exp (cmpGamma p 9 4 * cmpOc D.halfGraph ∅ V W (univ \ V) (univ \ W)) ≤ 2 := by
  have hr2 := pow_le_pow_left₀ (inv_nonneg.mpr (Real.sqrt_nonneg p)) (rate hp) 2
  have hg : 0 ≤ cmpGamma p 9 4 := by unfold cmpGamma; positivity
  refine (exp_small ?_).trans (by norm_num)
  apply (mul_le_mul_of_nonneg_left (occupancy V W) hg).trans
  unfold cmpGamma
  norm_num only [Nat.cast_ofNat]
  linarith [rate hp]

variable [Fact p.Prime]

private theorem monomial (hp : 2^46 ≤ p) (hW : WeilBound (ZMod p)) (h4 : FourCycleBound p)
    (hne : (injLabellings (ZMod p) D.halfGraph).Nonempty)
    (S : Finset (D.cut.Half × D.cut.Half)) (hS : IsNonstar S) (hsub : S ⊆ D.crossPairs)
    (f h : (D.cut.Half → ZMod p) → ℝ) :
    |(graphLaw D.halfGraph hne).expect (fun x => f x * (graphLaw D.halfGraph hne).expect
        (fun y => (∏ e ∈ S, chiPair D.sgn e x y) * h y))| ≤
      128 * (Real.sqrt p)⁻¹^2 * Real.sqrt ((graphLaw D.halfGraph hne).expect (fun x => f x^2)) *
        Real.sqrt ((graphLaw D.halfGraph hne).expect (fun x => h x^2)) := by
  obtain ⟨w, hw⟩ := singleton_witness hS
  have hb := extraction_compressed_class_two (by omega) h4 hW D.halfGraph D.sgn
    (fun j k => by unfold Cuts.SpecData.sgn; split_ifs <;> simp) D.sgn_antisymm hne half_card.le
    (ehat := 1/1000)
    (fun i => by simpa only [ZMod.card,Nat.cast_ofNat] using count_error hp i) (by norm_num)
    full_degree S S ∅ (fun e he => (mem_filter.mp (hsub he)).2)
    ⟨le_rfl,empty_subset _,by simp⟩ w hw (univ \ witV w) (univ \ witW w) (singleton_cover S w) f h
  simp only [cls_singleton, sum_singleton,union_empty,sdiff_self,bot_eq_empty,ZMod.card] at hb
  have hk : (2:ℝ)^twoCycleCount (witnessIdx S w) ≤ 2 := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (cmp_twoCycleCount_le_one (witnessIdx S w))
  have hs : Real.sqrt ((2:ℝ)^cmpEx D.halfGraph ∅ (witV w) (witW w)
      (univ \ witV w) (univ \ witW w)) ≤ 16 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by norm_num, (pow_le_pow_right₀ (by norm_num) (exposure hw)).trans (by norm_num)⟩
  refine hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
    (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  have hL : 0 ≤ cmpLambda0 D.halfGraph D.sgn p 9 (1/1000) 2 := by
    unfold cmpLambda0
    apply div_nonneg (by positivity)
    apply mul_nonneg (by positivity)
    exact prod_nonneg fun i _ => by norm_num only [Nat.cast_ofNat]; linarith [count_error hp i]
  calc _ ≤ 2 * (Real.sqrt (p:ℝ))⁻¹^2 * 16 * 2 * 2 := by
          gcongr
          · exact (lambda hp).trans (by norm_num)
          · exact occ_exp hp _ _
    _ = _ := by ring

/-- At every physical upper prime, the sum of all FE22 nonstar monomials
has operator norm at most 524288/p. -/
theorem nonstar (hp : 2^46 ≤ p) (hW : WeilBound (ZMod p)) (h4 : FourCycleBound p)
    (hne : (injLabellings (ZMod p) D.G).Nonempty) (v : EuclideanSpace ℝ (D.cut.Half → ZMod p)) :
    ‖Cx.nsOp D hne v‖ ≤ (524288 * (Real.sqrt p)⁻¹^2) * ‖v‖ := by
  have hk : Cx.nsKer (p := p) D = fun x y =>
      ∑ S ∈ nonstars D.crossPairs, ∏ e ∈ S, chiPair D.sgn e x y := by
    funext x y
    exact Cx.nsKer_eq D x y
  have hc : (nonstars D.crossPairs).card ≤ 4096 :=
    (card_filter_le _ _).trans (by rw [card_powerset,cross_count]; decide)
  have hcR : ((nonstars D.crossPairs).card : ℝ) ≤ 4096 := by exact_mod_cast hc
  unfold Cx.nsOp
  rw [hk]
  apply Cx.kernelOp_norm_le_of_bilinear _ _ (by positivity) _ v
  intro f h
  simp_rw [sum_mul,cmp_expect_sum,mul_sum]
  rw [cmp_expect_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  let q := (Real.sqrt (p:ℝ))⁻¹^2 * Real.sqrt ((D.halfLaw hne).expect (fun x => f x^2)) *
    Real.sqrt ((D.halfLaw hne).expect (fun x => h x^2))
  have hq : 0 ≤ q := by dsimp [q]; positivity
  calc _ ≤ ∑ _S ∈ nonstars D.crossPairs, 128*q := by
          apply sum_le_sum
          intro S hS
          apply (monomial hp hW h4 (D.half_nonempty hne) S (mem_nonstars.mp hS).2
            (mem_nonstars.mp hS).1 f h).trans_eq
          dsimp only [q, Cuts.SpecData.halfLaw]
          ring
    _ ≤ 4096 * (128*q) := by rw [sum_const,nsmul_eq_mul]; gcongr
    _ = _ := by dsimp [q]; ring

end Sarkozy.RecordInduction.UpperPrime.FE
