module

public import Supplement.SelectedUpperELGeometry
public import Supplement.SelectedUpperCompressedExposure

/-! Uniform compressed extraction for EL22. At most 3708 canonical
classes occur and each two-edge witness has exposure at most 28. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.EL

open Finset Sarkozy.Labellings Sarkozy.Extraction Sarkozy.ExtractionK Sarkozy.SpectralD

set_option synthInstance.maxSize 8192

private theorem occupancy (F : Finset (Site × Site)) (hF : F ⊆ E) (V W : Finset Site) :
    cmpOc D.halfGraph F V W (univ \ V) (univ \ W) ≤ 4032 := by
  have hsum (C : Finset Site) (h : Site → ℕ) (hh : ∀ v, h v ≤ 4) :
      ∑ v ∈ C, (2:ℝ)^(h v)*av (nbrCount D.halfGraph C v) ≤ 2016 := by
    have hc : (C.card:ℝ) ≤ 18 := by exact_mod_cast (card_le_univ C).trans_eq half_card
    calc _ ≤ ∑ _v ∈ C, (16:ℝ)*7 := by
           apply sum_le_sum
           intro v _
           have ht := (coverRow_nbrCount_le D.halfGraph C v).trans (half_degree v)
           have ha : av (nbrCount D.halfGraph C v) ≤ 7 := by
             generalize nbrCount D.halfGraph C v = t at ht ⊢
             interval_cases t <;> norm_num [av]
           exact mul_le_mul ((pow_le_pow_right₀ (by norm_num) (hh v)).trans (by norm_num)) ha
             (by unfold av; positivity [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=nbrCount D.halfGraph C v+1)]) (by norm_num)
         _ = C.card*(16*7:ℝ) := by rw [sum_const,nsmul_eq_mul]
         _ ≤ _ := by linarith
  have hd : ∀ i : Site, cmpHx E i ≤ 4 ∧ cmpHz E i ≤ 4 := by decide +kernel
  have hx (v : Site) : cmpHx F v ≤ 4 :=
    (card_le_card (show univ.filter (fun j => (v,j) ∈ F) ⊆ univ.filter (fun j => (v,j) ∈ E) from
      fun j hj => mem_filter.mpr ⟨mem_univ _,hF (mem_filter.mp hj).2⟩)).trans (hd v).1
  have hz (v : Site) : cmpHz F v ≤ 4 :=
    (card_le_card (show univ.filter (fun i => (i,v) ∈ F) ⊆ univ.filter (fun i => (i,v) ∈ E) from
      fun i hi => mem_filter.mpr ⟨mem_univ _,hF (mem_filter.mp hi).2⟩)).trans (hd v).2
  unfold cmpOc
  simp only [union_sdiff_of_subset (subset_univ V),union_sdiff_of_subset (subset_univ W),sdiff_self,bot_eq_empty,sum_empty,add_zero]
  exact (add_le_add (hsum _ _ hx) (hsum _ _ hz)).trans (by norm_num)

variable {p : ℕ} [Fact p.Prime]

private theorem one_class (hp : 2^46 ≤ p) (hW : WeilBound (ZMod p)) (h4 : FourCycleBound p)
    (hne : (injLabellings (ZMod p) D.halfGraph).Nonempty)
    (d : Finset (Site × Site) × Finset (Site × Site)) (hd : d ∈ compressedPartition rank E)
    (f h : (Site → ZMod p) → ℝ) :
    |(graphLaw D.halfGraph hne).expect (fun x => f x * (graphLaw D.halfGraph hne).expect
      (fun y => (∑ S ∈ cls E d.1 d.2, ∏ e ∈ S, chiPair D.sgn e x y) * h y))| ≤
      40000*(Real.sqrt p)⁻¹^2 * Real.sqrt ((graphLaw D.halfGraph hne).expect (fun x => f x^2)) *
        Real.sqrt ((graphLaw D.halfGraph hne).expect (fun x => h x^2)) := by
  have hcd := (isExactPartition_compressedPartition rank rank_injective.injOn).1 d hd
  obtain ⟨S,hS,hSd⟩ := mem_image.mp hd
  have hs := compressedDatum_spec rank E (mem_nonstars.mp hS).2
  rw [hSd] at hs
  obtain ⟨w,hw⟩ := IsCompressedDatum.exists_witness rank hs
  let V := witV w
  let W := witW w
  let F := E \ (d.1 ∪ d.2)
  have hb := extraction_compressed_class_two (by omega) h4 hW D.halfGraph D.sgn
    (fun j k => by unfold Cuts.SpecData.sgn; split_ifs <;> simp) D.sgn_antisymm hne half_card.le
    (ehat:=1/1000) (fun j => by simpa only [ZMod.card,Nat.cast_ofNat] using count_error hp j)
    (by norm_num) full_degree E d.1 d.2 (fun e he => (mem_filter.mp (cross_eq ▸ he : e ∈ D.crossPairs)).2)
    hcd w hw (univ \ V) (univ \ W) (CompressedSize.complement_cover ..) f h
  simp only [ZMod.card] at hb
  refine hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  have hk : (2:ℝ)^twoCycleCount (witnessIdx d.1 w) ≤ 2 := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (cmp_twoCycleCount_le_one (witnessIdx d.1 w))
  have hX : cmpEx D.halfGraph F V W (univ \ V) (univ \ W) ≤ 28 :=
    CompressedSize.exposure D.halfGraph E d.1 d.2 w hw hcd.1 (d:=3) cross_sizes.1 cross_sizes.2 half_degree
  have hS : Real.sqrt ((2:ℝ)^cmpEx D.halfGraph F V W (univ \ V) (univ \ W)) ≤ 16384 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by norm_num,(pow_le_pow_right₀ (by norm_num) hX).trans (by norm_num)⟩
  have hL : 0 ≤ cmpLambda0 D.halfGraph D.sgn p 18 (1/1000) 2 := by
    unfold cmpLambda0
    apply div_nonneg (by positivity)
    apply mul_nonneg (by norm_num)
    exact prod_nonneg fun j _ => by norm_num only [Nat.cast_ofNat]; linarith [count_error hp j]
  have hExp : Real.exp (cmpGamma (p:ℝ) 18 8 * cmpOc D.halfGraph F V W (univ \ V) (univ \ W)) ≤ 100/99 := by
    apply FE.exp_small ((mul_le_mul_of_nonneg_left (occupancy F sdiff_subset V W) (cmpGamma_nonneg _ _ _)).trans _)
    unfold cmpGamma
    norm_num only [Nat.cast_ofNat]
    have hr2 := pow_le_pow_left₀ (inv_nonneg.mpr (Real.sqrt_nonneg p)) (FE.rate hp) 2
    linarith [FE.rate hp]
  have hcoef := mul_le_mul (mul_le_mul (mul_le_mul hk hS (Real.sqrt_nonneg _) (by norm_num)) (lambda hp) hL
    (by norm_num)) hExp (Real.exp_pos _).le (by norm_num)
  have h' := mul_le_mul_of_nonneg_left (hcoef.trans (by norm_num : 2*16384*(6/5:ℝ)*(100/99) ≤ 40000))
    (sq_nonneg (Real.sqrt (p:ℝ))⁻¹)
  convert h' using 1 <;> ring

theorem nonstar_count (hp : 2^46 ≤ p) (hW : WeilBound (ZMod p)) (h4 : FourCycleBound p)
    (hne : (injLabellings (ZMod p) D.G).Nonempty) (v : EuclideanSpace ℝ (Site → ZMod p)) :
    ‖Cx.nsOp D hne v‖ ≤ (150000000/(p:ℝ))*‖v‖ := by
  let C := compressedPartition rank E
  have hpart := isExactPartition_compressedPartition rank (rank_injective.injOn (s:=↑E))
  have hker : Cx.nsKer (p:=p) D = fun x y => ∑ d ∈ C, ∑ S ∈ cls E d.1 d.2, ∏ e ∈ S, chiPair D.sgn e x y := by
    funext x y
    rw [Cx.nsKer_eq,cross_eq,←hpart.2.2]
    exact sum_biUnion hpart.2.1
  unfold Cx.nsOp
  rw [hker]
  apply Cx.kernelOp_norm_le_of_bilinear _ _ (by positivity) _ v
  intro f h
  let q := (Real.sqrt (p:ℝ))⁻¹^2 * Real.sqrt ((D.halfLaw hne).expect (fun x => f x^2)) *
    Real.sqrt ((D.halfLaw hne).expect (fun x => h x^2))
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  simp_rw [sum_mul,cmp_expect_sum,mul_sum]
  rw [cmp_expect_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  calc _ ≤ ∑ _d ∈ C, 40000*q := by
          apply sum_le_sum
          intro d hd
          have step := one_class hp hW h4 (D.half_nonempty hne) d hd f h
          simp_rw [sum_mul,cmp_expect_sum,mul_sum] at step
          apply step.trans_eq
          dsimp only [q,Cuts.SpecData.halfLaw]
          ring
       _ ≤ 3708*(40000*q) := by
          rw [sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast class_count) (mul_nonneg (by norm_num) hq)
       _ ≤ 150000000*q := by linarith
       _ = _ := by dsimp only [q]; rw [inv_pow,Real.sq_sqrt (Nat.cast_nonneg p)]; ring

end Sarkozy.RecordInduction.UpperPrime.EL
