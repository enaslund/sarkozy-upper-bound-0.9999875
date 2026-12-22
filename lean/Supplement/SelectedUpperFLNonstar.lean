module

public import Supplement.SelectedUpperFLGeometry
public import Supplement.SelectedUpperWitnessRectangle
public import Supplement.SelectedUpperCombinedExposure

/-! Uniform compressed extraction for FL22. The canonical partition has at most 4374 classes. At most 96 of
them contain a complete witness rectangle, and at most 714 use exclusively degree-ten sites. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.FL

open Finset Sarkozy.Labellings Sarkozy.Extraction Sarkozy.ExtractionK Sarkozy.SpectralD

set_option synthInstance.maxSize 8192

private theorem occupancy (F : Finset (Site × Site)) (hF : F ⊆ E) (V W : Finset Site) :
    cmpOc D.halfGraph F V W (univ \ V) (univ \ W) ≤ 25344 := by
  have hsum (C : Finset Site) (h : Site → ℕ) (hh : ∀ v, h v ≤ 6) :
      ∑ v ∈ C, (2:ℝ)^(h v)*av (nbrCount D.halfGraph C v) ≤ 12672 := by
    have hc : (C.card:ℝ) ≤ 18 := by exact_mod_cast (card_le_univ C).trans_eq half_card
    calc _ ≤ ∑ _v ∈ C, (64:ℝ)*11 := by
           apply sum_le_sum
           intro v _
           have ht := (coverRow_nbrCount_le D.halfGraph C v).trans (half_degree v)
           have ha : av (nbrCount D.halfGraph C v) ≤ 11 := by
             generalize nbrCount D.halfGraph C v = t at ht ⊢
             interval_cases t <;> norm_num [av]
           exact mul_le_mul ((pow_le_pow_right₀ (by norm_num) (hh v)).trans (by norm_num)) ha
             (by unfold av; positivity [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=nbrCount D.halfGraph C v+1)]) (by norm_num)
         _ = C.card*(64*11:ℝ) := by rw [sum_const,nsmul_eq_mul]
         _ ≤ _ := by linarith
  let T : Finset (Site × Site) := E
  have hd : ∀ i : Site, cmpHx T i ≤ 6 ∧ cmpHz T i ≤ 6 := by decide +kernel
  have hx (v : Site) : cmpHx F v ≤ 6 :=
    (card_le_card (show univ.filter (fun j => (v,j) ∈ F) ⊆ univ.filter (fun j => (v,j) ∈ T) from
      fun j hj => mem_filter.mpr ⟨mem_univ _,hF (mem_filter.mp hj).2⟩)).trans (hd v).1
  have hz (v : Site) : cmpHz F v ≤ 6 :=
    (card_le_card (show univ.filter (fun i => (i,v) ∈ F) ⊆ univ.filter (fun i => (i,v) ∈ T) from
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
      (1 + (if d.1 ⊆ heavyEdges then (1:ℝ) else 0) + (if 4 ≤ d.1.card then 2 else 0)) * 137000*(Real.sqrt p)⁻¹^2 * Real.sqrt ((graphLaw D.halfGraph hne).expect (fun x => f x^2)) *
        Real.sqrt ((graphLaw D.halfGraph hne).expect (fun x => h x^2)) := by
  have hcd := (isExactPartition_compressedPartition rank rank_injective.injOn).1 d hd
  obtain ⟨S,hS,hSd⟩ := mem_image.mp hd
  have hs := compressedDatum_spec rank E (mem_nonstars.mp hS).2
  rw [hSd] at hs
  obtain ⟨w,hw,hspan⟩ := CompressedSize.exists_spanning rank hs
  let V := witV w
  let W := witW w
  let F := E \ (d.1 ∪ d.2)
  have hb := extraction_compressed_class_two (by omega) h4 hW D.halfGraph D.sgn
    (fun j k => by unfold Cuts.SpecData.sgn; split_ifs <;> simp) D.sgn_antisymm hne half_card.le
    (ehat:=1/1000) (fun j => by simpa only [ZMod.card,Nat.cast_ofNat] using (count_error hp j).trans (by norm_num : (1/10000:ℝ) ≤ 1/1000))
    (by norm_num) full_degree E d.1 d.2 (fun e he => (mem_filter.mp (cross_eq ▸ he : e ∈ D.crossPairs)).2)
    hcd w hw (univ \ V) (univ \ W) (CompressedSize.complement_cover ..) f h
  simp only [ZMod.card] at hb
  refine hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  let a := if 4 ≤ d.1.card then (2:ℝ) else 1
  have hk : (2:ℝ)^twoCycleCount (witnessIdx d.1 w) ≤ a := CompressedSize.factor_bound hw
  have ha : 0 ≤ a := by dsimp [a]; split <;> norm_num
  have hl (v : Site) : (E.filter (fun e => e.1=v)).card + rowsDeg0 D.halfGraph v ≤ 10 := by
    rw [cross_tally.1, Nat.add_comm]; exact full_degree v
  have hr (v : Site) : (E.filter (fun e => e.2=v)).card + rowsDeg0 D.halfGraph v ≤ 10 := by
    rw [cross_tally.2, Nat.add_comm]; exact full_degree v
  have hX : cmpEx D.halfGraph F V W (univ \ V) (univ \ W) ≤ 36 :=
    CompressedSize.exposure_of_total D.halfGraph E d.1 d.2 w hw hcd.1 (d:=9) hl hr
  let t := if d.1 ⊆ heavyEdges then (2:ℝ) else 1
  have ht : 0 ≤ t := by dsimp only [t]; split <;> norm_num
  have hX' (h : ¬d.1 ⊆ heavyEdges) : cmpEx D.halfGraph F V W (univ \ V) (univ \ W) ≤ 34 := by
    have hnot : ¬ (heavy (w 0).1 = true ∧ heavy (w 1).1 = true ∧
      heavy (w 0).2 = true ∧ heavy (w 1).2 = true) := by
      rintro ⟨a,b,c,t⟩
      apply h
      intro e he
      obtain ⟨hx,hy⟩ := hspan e he
      simp only [Fin.exists_fin_two] at hx hy
      apply mem_filter.mpr ⟨hcd.1 he,?_⟩
      rcases hx with hx | hx <;> rcases hy with hy | hy <;> simp [heavyEdge,←hx,←hy,a,b,c,t]
    have hl' (v : Site) : (E.filter (fun e => e.1=v)).card + rowsDeg0 D.halfGraph v ≤ budget v+1 := by
      rw [cross_tally.1,Nat.add_comm]; exact varied_degree v
    have hr' (v : Site) : (E.filter (fun e => e.2=v)).card + rowsDeg0 D.halfGraph v ≤ budget v+1 := by
      rw [cross_tally.2,Nat.add_comm]; exact varied_degree v
    apply (CompressedSize.exposure_of_site_degrees D.halfGraph E d.1 d.2 w hw hcd.1 budget hl' hr').trans
    simp only [Fin.sum_univ_two,budget]
    split_ifs <;> first | decide | exact (hnot ⟨by assumption,by assumption,by assumption,by assumption⟩).elim
  have hS : Real.sqrt ((2:ℝ)^cmpEx D.halfGraph F V W (univ \ V) (univ \ W)) ≤ t*131072 := by
    by_cases h : d.1 ⊆ heavyEdges
    · simp only [t,ite_eq_left h]
      exact Real.sqrt_le_iff.mpr ⟨by norm_num,(pow_le_pow_right₀ (by norm_num) hX).trans (by norm_num)⟩
    · simp only [t,ite_eq_right h,one_mul]
      exact Real.sqrt_le_iff.mpr ⟨by norm_num,(pow_le_pow_right₀ (by norm_num) (hX' h)).trans (by norm_num)⟩
  have hL : 0 ≤ cmpLambda0 D.halfGraph D.sgn p 18 (1/1000) 2 := by
    unfold cmpLambda0
    apply div_nonneg (by positivity)
    apply mul_nonneg (by norm_num)
    exact prod_nonneg fun j _ => by norm_num only [Nat.cast_ofNat]; linarith [count_error hp j]
  have hExp : Real.exp (cmpGamma (p:ℝ) 18 10 * cmpOc D.halfGraph F V W (univ \ V) (univ \ W)) ≤ 100/99 := by
    apply FE.exp_small ((mul_le_mul_of_nonneg_left (occupancy F sdiff_subset V W) (cmpGamma_nonneg _ _ _)).trans _)
    unfold cmpGamma
    norm_num only [Nat.cast_ofNat]
    have hr2 := pow_le_pow_left₀ (inv_nonneg.mpr (Real.sqrt_nonneg p)) (FE.rate hp) 2
    linarith [FE.rate hp]
  have hcoef := mul_le_mul (mul_le_mul (mul_le_mul hk hS (Real.sqrt_nonneg _) ha) (lambda hp) hL
    (by positivity)) hExp (Real.exp_pos _).le (by positivity)
  have hprice : a*(t*131072)*(103/100)*(100/99) ≤
      (1 + (if d.1 ⊆ heavyEdges then (1:ℝ) else 0) + (if 4 ≤ d.1.card then 2 else 0))*137000 := by
    dsimp only [a,t]
    split_ifs <;> norm_num
  have move (b r s l t a k : ℝ) (hr : 0 ≤ r) (h : b*s*l*t ≤ a*k) :
      b*r*s*l*t ≤ a*k*r := by
    calc _ = r*(b*s*l*t) := by ring
         _ ≤ r*(a*k) := mul_le_mul_of_nonneg_left h hr
         _ = _ := by ring
  exact move _ _ _ _ _ _ _ (sq_nonneg _) (hcoef.trans hprice)

theorem nonstar_count (hp : 2^46 ≤ p) (hW : WeilBound (ZMod p)) (h4 : FourCycleBound p)
    (hne : (injLabellings (ZMod p) D.G).Nonempty) (v : EuclideanSpace ℝ (Site → ZMod p)) :
    ‖Cx.nsOp D hne v‖ ≤ (724000000/(p:ℝ))*‖v‖ := by
  let C := compressedPartition rank E
  have hpart := isExactPartition_compressedPartition rank (rank_injective.injOn (s:=(fun t : Finset (Site × Site) => (t : Set _)) E))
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
  calc _ ≤ ∑ d ∈ C, (1 + (if d.1 ⊆ heavyEdges then (1:ℝ) else 0) + (if 4 ≤ d.1.card then 2 else 0))*(137000*q) := by
          apply sum_le_sum
          intro d hd
          have step := one_class hp hW h4 (D.half_nonempty hne) d hd f h
          simp_rw [sum_mul,cmp_expect_sum,mul_sum] at step
          apply step.trans_eq
          dsimp only [q,Cuts.SpecData.halfLaw]
          ring
       _ ≤ (4374+714+2*96)*(137000*q) := by
          rw [←sum_mul]
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg (by norm_num) hq)
          rw [sum_add_distrib,sum_add_distrib,sum_const,←sum_filter,←sum_filter,sum_const,sum_const]
          simp only [nsmul_eq_mul,mul_one]
          have hC : (C.card:ℝ) ≤ 4374 := by exact_mod_cast class_count
          have hH : ((C.filter fun d => d.1 ⊆ heavyEdges).card:ℝ) ≤ 714 := by exact_mod_cast heavy_count
          have hR : ((C.filter fun d => 4 ≤ d.1.card).card:ℝ) ≤ 96 := by exact_mod_cast rectangle_count
          linarith
       _ ≤ 724000000*q := by linarith
       _ = _ := by dsimp only [q]; rw [inv_pow,Real.sq_sqrt (Nat.cast_nonneg p)]; ring

end Sarkozy.RecordInduction.UpperPrime.FL
