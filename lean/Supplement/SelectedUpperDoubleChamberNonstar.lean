module

public import Supplement.SelectedUpperDoubleChamberGeometry
public import Supplement.SelectedUpperCombinedExposure

/-! Uniform compressed extraction for EL21 and FL21. At most 6410 canonical
classes occur and each two-edge witness has exposure at most 36. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.DoubleChamber

open Finset Sarkozy.Labellings Sarkozy.Extraction Sarkozy.ExtractionK Sarkozy.SpectralD

set_option synthInstance.maxSize 8192

variable (c : Kind)

private theorem occupancy (F : Finset (Site × Site)) (hF : F ⊆ (E c)) (V W : Finset Site) :
    cmpOc (data c).halfGraph F V W (univ \ V) (univ \ W) ≤ 175104 := by
  have hsum (C : Finset Site) (h : Site → ℕ) (hh : ∀ v, h v ≤ 8) :
      ∑ v ∈ C, (2:ℝ)^(h v)*av (nbrCount (data c).halfGraph C v) ≤ 87552 := by
    have hc : (C.card:ℝ) ≤ 18 := by exact_mod_cast (card_le_univ C).trans_eq half_card
    calc _ ≤ ∑ _v ∈ C, (256:ℝ)*19 := by
           apply sum_le_sum
           intro v _
           have ht := (coverRow_nbrCount_le (data c).halfGraph C v).trans ((half_degree c) v)
           have ha : av (nbrCount (data c).halfGraph C v) ≤ 19 := by
             generalize nbrCount (data c).halfGraph C v = t at ht ⊢
             interval_cases t <;> norm_num [av]
           exact mul_le_mul ((pow_le_pow_right₀ (by norm_num) (hh v)).trans (by norm_num)) ha
             (by unfold av; positivity [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=nbrCount (data c).halfGraph C v+1)]) (by norm_num)
         _ = C.card*(256*19:ℝ) := by rw [sum_const,nsmul_eq_mul]
         _ ≤ _ := by linarith
  have hd : ∀ i : Site, cmpHx (E c) i ≤ 8 ∧ cmpHz (E c) i ≤ 8 := by cases c <;> decide +kernel
  have hx (v : Site) : cmpHx F v ≤ 8 :=
    (card_le_card (show univ.filter (fun j => (v,j) ∈ F) ⊆ univ.filter (fun j => (v,j) ∈ (E c)) from
      fun j hj => mem_filter.mpr ⟨mem_univ _,hF (mem_filter.mp hj).2⟩)).trans (hd v).1
  have hz (v : Site) : cmpHz F v ≤ 8 :=
    (card_le_card (show univ.filter (fun i => (i,v) ∈ F) ⊆ univ.filter (fun i => (i,v) ∈ (E c)) from
      fun i hi => mem_filter.mpr ⟨mem_univ _,hF (mem_filter.mp hi).2⟩)).trans (hd v).2
  unfold cmpOc
  simp only [union_sdiff_of_subset (subset_univ V),union_sdiff_of_subset (subset_univ W),sdiff_self,bot_eq_empty,sum_empty,add_zero]
  exact (add_le_add (hsum _ _ hx) (hsum _ _ hz)).trans (by norm_num)

variable {p : ℕ} [Fact p.Prime]

private theorem one_class (hp : 2^47 ≤ p) (hW : WeilBound (ZMod p)) (h4 : FourCycleBound p)
    (hne : (injLabellings (ZMod p) (data c).halfGraph).Nonempty)
    (d : Finset (Site × Site) × Finset (Site × Site)) (hd : d ∈ compressedPartition rank (E c))
    (f h : (Site → ZMod p) → ℝ) :
    |(graphLaw (data c).halfGraph hne).expect (fun x => f x * (graphLaw (data c).halfGraph hne).expect
      (fun y => (∑ S ∈ cls (E c) d.1 d.2, ∏ e ∈ S, chiPair (data c).sgn e x y) * h y))| ≤
      575000*(Real.sqrt p)⁻¹^2 * Real.sqrt ((graphLaw (data c).halfGraph hne).expect (fun x => f x^2)) *
        Real.sqrt ((graphLaw (data c).halfGraph hne).expect (fun x => h x^2)) := by
  have h46 : 2^46 ≤ p := by omega
  have hcd := (isExactPartition_compressedPartition rank rank_injective.injOn).1 d hd
  obtain ⟨S,hS,hSd⟩ := mem_image.mp hd
  have hs := compressedDatum_spec rank (E c) (mem_nonstars.mp hS).2
  rw [hSd] at hs
  obtain ⟨w,hw⟩ := IsCompressedDatum.exists_witness rank hs
  let V := witV w
  let W := witW w
  let F := (E c) \ (d.1 ∪ d.2)
  have hb := extraction_compressed_class_two (by omega) h4 hW (data c).halfGraph (data c).sgn
    (fun j k => by unfold Cuts.SpecData.sgn; split_ifs <;> simp) (data c).sgn_antisymm hne (half_card_data c).le
    (ehat:=1/1000) (fun j => by simpa only [ZMod.card,Nat.cast_ofNat] using ((count_error c) h46 j).trans (by norm_num : (1/10000:ℝ) ≤ 1/1000))
    (by norm_num) (full_degree c) (E c) d.1 d.2 (fun e he => (mem_filter.mp ((cross_eq c) ▸ he : e ∈ (data c).crossPairs)).2)
    hcd w hw (univ \ V) (univ \ W) (CompressedSize.complement_cover ..) f h
  simp only [ZMod.card] at hb
  refine hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  have hk : (2:ℝ)^twoCycleCount (witnessIdx d.1 w) ≤ 2 := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (cmp_twoCycleCount_le_one (witnessIdx d.1 w))
  have hl (v : Site) : ((E c).filter (fun e => e.1=v)).card + rowsDeg0 (data c).halfGraph v ≤ 10 := by
    rw [(cross_tally c).1, Nat.add_comm]
    exact degree_budget c v
  have hr (v : Site) : ((E c).filter (fun e => e.2=v)).card + rowsDeg0 (data c).halfGraph v ≤ 10 := by
    rw [(cross_tally c).2, Nat.add_comm]
    exact degree_budget c v
  have hX : cmpEx (data c).halfGraph F V W (univ \ V) (univ \ W) ≤ 36 :=
    CompressedSize.exposure_of_total (data c).halfGraph (E c) d.1 d.2 w hw hcd.1 (d:=9) hl hr
  have hS : Real.sqrt ((2:ℝ)^cmpEx (data c).halfGraph F V W (univ \ V) (univ \ W)) ≤ 262144 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by norm_num,(pow_le_pow_right₀ (by norm_num) hX).trans (by norm_num)⟩
  have hL : 0 ≤ cmpLambda0 (data c).halfGraph (data c).sgn p 18 (1/1000) 2 := by
    unfold cmpLambda0
    apply div_nonneg (by positivity)
    apply mul_nonneg (by norm_num)
    exact prod_nonneg fun j _ => by norm_num only [Nat.cast_ofNat]; linarith [(count_error c) h46 j]
  have hExp : Real.exp (cmpGamma (p:ℝ) 18 10 * cmpOc (data c).halfGraph F V W (univ \ V) (univ \ W)) ≤ 50/47 := by
    refine (Real.exp_le_exp.mpr ?_).trans ((Real.exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 3/50) (by norm_num)).trans (by norm_num))
    apply ((mul_le_mul_of_nonneg_left ((occupancy c) F sdiff_subset V W) (cmpGamma_nonneg _ _ _)).trans _)
    unfold cmpGamma
    norm_num only [Nat.cast_ofNat]
    have hr2 := pow_le_pow_left₀ (inv_nonneg.mpr (Real.sqrt_nonneg p)) (FE.rate h46) 2
    linarith [FE.rate h46]
  have hcoef := mul_le_mul (mul_le_mul (mul_le_mul hk hS (Real.sqrt_nonneg _) (by norm_num)) ((lambda c) h46) hL
    (by norm_num)) hExp (Real.exp_pos _).le (by norm_num)
  have h' := mul_le_mul_of_nonneg_left (hcoef.trans (by norm_num : 2*262144*(103/100:ℝ)*(50/47) ≤ 575000))
    (sq_nonneg (Real.sqrt (p:ℝ))⁻¹)
  convert h' using 1 <;> ring

theorem nonstar_count (hp : 2^47 ≤ p) (hW : WeilBound (ZMod p)) (h4 : FourCycleBound p)
    (hne : (injLabellings (ZMod p) (data c).G).Nonempty) (v : EuclideanSpace ℝ (Site → ZMod p)) :
    ‖Cx.nsOp (data c) hne v‖ ≤ (3690000000/(p:ℝ))*‖v‖ := by
  let C := compressedPartition rank (E c)
  have hpart := isExactPartition_compressedPartition rank (rank_injective.injOn (s:=↑(E c)))
  have hker : Cx.nsKer (p:=p) (data c) = fun x y => ∑ d ∈ C, ∑ S ∈ cls (E c) d.1 d.2, ∏ e ∈ S, chiPair (data c).sgn e x y := by
    funext x y
    rw [Cx.nsKer_eq,(cross_eq c),←hpart.2.2]
    exact sum_biUnion hpart.2.1
  unfold Cx.nsOp
  rw [hker]
  apply Cx.kernelOp_norm_le_of_bilinear _ _ (by positivity) _ v
  intro f h
  let q := (Real.sqrt (p:ℝ))⁻¹^2 * Real.sqrt (((data c).halfLaw hne).expect (fun x => f x^2)) *
    Real.sqrt (((data c).halfLaw hne).expect (fun x => h x^2))
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  simp_rw [sum_mul,cmp_expect_sum,mul_sum]
  rw [cmp_expect_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  calc _ ≤ ∑ _d ∈ C, 575000*q := by
          apply sum_le_sum
          intro d hd
          have step := (one_class c) hp hW h4 ((data c).half_nonempty hne) d hd f h
          simp_rw [sum_mul,cmp_expect_sum,mul_sum] at step
          apply step.trans_eq
          dsimp only [q,Cuts.SpecData.halfLaw]
          ring
       _ ≤ 6410*(575000*q) := by
          rw [sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast (class_count c)) (mul_nonneg (by norm_num) hq)
       _ ≤ 3690000000*q := by linarith
       _ = _ := by dsimp only [q]; rw [inv_pow,Real.sq_sqrt (Nat.cast_nonneg p)]; ring

end Sarkozy.RecordInduction.UpperPrime.DoubleChamber
