module

public import Supplement.SelectedUpperChamberPartition

/-! The two cylinder partitions bound each complete chamber nonstar operator
by 2385/p throughout the upper range. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.Chamber.Certificate

open Finset Sarkozy.Labellings Sarkozy.Extraction Sarkozy.ExtractionK Sarkozy.SpectralD

set_option synthInstance.maxSize 8192

variable (c : Kind)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem occupancy_price (i : (Row c)) :
    cmpOc (data c).halfGraph ((free c) i) (witV ((W c) i)) (witW ((W c) i)) ((X c) i) ((Y c) i) ≤ 18480 := by
  have hb : ∀ j : (Row c), ∀ k : Site, cmpHx ((free c) j) k ≤ 4 ∧ cmpHz ((free c) j) k ≤ 4 := by
    cases c <;> decide +kernel
  have hx (k : Site) := (hb i k).1
  have hz (k : Site) := (hb i k).2
  have hsum (S : Finset Site) (e : Site → ℕ) (he : ∀ k, e k ≤ 7) :
      ∑ k ∈ S, (2:ℝ)^(e k)*av (nbrCount (data c).halfGraph S k) ≤ 4608 := by
    have hC : (S.card : ℝ) ≤ 9 := by exact_mod_cast (card_le_univ S).trans_eq half_card
    calc _ ≤ ∑ _k ∈ S, (128:ℝ)*4 := by
             apply sum_le_sum
             intro k _
             have hd := (coverRow_nbrCount_le (data c).halfGraph S k).trans ((half_degree c) k)
             have hav : av (nbrCount (data c).halfGraph S k) ≤ 4 := by
               generalize nbrCount (data c).halfGraph S k = m at hd ⊢
               interval_cases m <;> norm_num [av]
             exact mul_le_mul ((pow_le_pow_right₀ (by norm_num) (he k)).trans (by norm_num)) hav
               (by unfold av; positivity [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := nbrCount (data c).halfGraph S k + 1)]) (by norm_num)
         _ = (S.card:ℝ)*(128*4) := by rw [sum_const,nsmul_eq_mul]
         _ ≤ 4608 := by linarith
  have hrow (k : Site) := (half_degree c) k
  unfold cmpOc
  apply (add_le_add (add_le_add (add_le_add (hsum _ _ (fun k => (hx k).trans (by norm_num)))
    (hsum _ _ (fun k => by have := hx k; have := hrow k; omega)))
    (hsum _ _ (fun k => (hz k).trans (by norm_num))))
    (hsum _ _ (fun k => by have := hz k; have := hrow k; omega))).trans
  norm_num

variable {p : ℕ} [Fact p.Prime]

private theorem class_bound (hp : 2^46 ≤ p) (hW : WeilBound (ZMod p)) (h4 : FourCycleBound p)
    (hne : (injLabellings (ZMod p) (data c).halfGraph).Nonempty) (i : (Row c))
    (f h : (Site → ZMod p) → ℝ) :
    |(graphLaw (data c).halfGraph hne).expect (fun x => f x * (graphLaw (data c).halfGraph hne).expect
      (fun y => (∑ S ∈ (family c) i, ∏ e ∈ S, chiPair (data c).sgn e x y) * h y))| ≤
      (((2:ℝ)^(table c)[i].cycles * ((table c)[i].twicePrice:ℝ))*(21/40))*(Real.sqrt p)⁻¹^2 *
        Real.sqrt ((graphLaw (data c).halfGraph hne).expect (fun x => f x^2)) *
        Real.sqrt ((graphLaw (data c).halfGraph hne).expect (fun x => h x^2)) := by
  have hbound := extraction_compressed_class_two (by omega) h4 hW (data c).halfGraph (data c).sgn
    (fun j k => by unfold Cuts.SpecData.sgn; split_ifs <;> simp) (data c).sgn_antisymm hne (half_card_data c).le
    (ehat := 1/1000) (fun j => by simpa only [ZMod.card,Nat.cast_ofNat] using ((count_error c) hp j).trans (by norm_num : (1/100000:ℝ) ≤ 1/1000))
    (by norm_num) (full_degree c) (allEdges c) ((P c) i) ((A c) i) (fun e he => (mem_filter.mp ((cross_eq c) ▸ he : e ∈ (data c).crossPairs)).2)
    ((data_checks c) i) ((W c) i) ((witness c) i) ((X c) i) ((Y c) i) ((cover c) i) f h
  rw [(cycle_count c) i] at hbound
  simp only [ZMod.card] at hbound
  apply hbound.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  have hcost := (cost_checks c) i
  let k := cmpEx (data c).halfGraph ((free c) i) (witV ((W c) i)) (witW ((W c) i)) ((X c) i) ((Y c) i)
  have hs : Real.sqrt ((2:ℝ)^k) ≤ (table c)[i].twicePrice/2 := by
    have hNat : 4*2^k ≤ (table c)[i].twicePrice^2 :=
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hcost.1)).trans hcost.2
    have hR : (4:ℝ)*2^k ≤ ((table c)[i].twicePrice:ℝ)^2 := by exact_mod_cast hNat
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by linarith⟩
  have hg : 0 ≤ cmpGamma (p:ℝ) 9 7 := cmpGamma_nonneg _ _ _
  have harg := mul_le_mul_of_nonneg_left ((occupancy_price c) i) hg
  have hex : Real.exp (cmpGamma (p:ℝ) 9 7 * cmpOc (data c).halfGraph ((free c) i) (witV ((W c) i)) (witW ((W c) i)) ((X c) i) ((Y c) i)) ≤ 100/99 := by
    apply FE.exp_small (harg.trans _)
    unfold cmpGamma
    norm_num only [Nat.cast_ofNat]
    have hr2 := pow_le_pow_left₀ (inv_nonneg.mpr (Real.sqrt_nonneg p)) (FE.rate hp) 2
    linarith [FE.rate hp]
  have hL : 0 ≤ cmpLambda0 (data c).halfGraph (data c).sgn p 9 (1/1000) 2 := by
    unfold cmpLambda0
    apply div_nonneg (by positivity)
    apply mul_nonneg (by positivity)
    exact prod_nonneg fun j _ => by norm_num only [Nat.cast_ofNat]; linarith [(count_error c) hp j]
  let a := (2:ℝ)^(table c)[i].cycles
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hs' := mul_le_mul_of_nonneg_left hs (mul_nonneg ha (sq_nonneg (Real.sqrt (p:ℝ))⁻¹))
  have h' := mul_le_mul (mul_le_mul hs' ((lambda c) hp) hL (by positivity)) hex (Real.exp_pos _).le (by positivity)
  apply h'.trans
  dsimp only [a]
  calc _ = ((2:ℝ)^(table c)[i].cycles * ((table c)[i].twicePrice:ℝ)) * (103/198) * (Real.sqrt (p:ℝ))⁻¹^2 := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by norm_num) (by positivity)) (sq_nonneg _)


theorem nonstar_count (hp : 2^46 ≤ p) (hW : WeilBound (ZMod p)) (h4 : FourCycleBound p)
    (hne : (injLabellings (ZMod p) (data c).G).Nonempty) (v : EuclideanSpace ℝ (Site → ZMod p)) :
    ‖Cx.nsOp (data c) hne v‖ ≤ (2385/(p:ℝ))*‖v‖ := by
  have hk : Cx.nsKer (p := p) (data c) = fun x y => ∑ i : (Row c), ∑ S ∈ (family c) i, ∏ e ∈ S, chiPair (data c).sgn e x y := by
    funext x y
    rw [Cx.nsKer_eq,(cross_eq c),←(exhaustive c),sum_biUnion (disjoint_classes c)]
  unfold Cx.nsOp
  rw [hk]
  apply Cx.kernelOp_norm_le_of_bilinear _ _ (by positivity) _ v
  intro f h
  let q := (Real.sqrt (p:ℝ))⁻¹^2 * Real.sqrt (((data c).halfLaw hne).expect (fun x => f x^2)) *
    Real.sqrt (((data c).halfLaw hne).expect (fun x => h x^2))
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  simp_rw [sum_mul,cmp_expect_sum,mul_sum]
  rw [cmp_expect_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  calc _ ≤ ∑ i : (Row c), ((2:ℝ)^(table c)[i].cycles * ((table c)[i].twicePrice:ℝ))*((21/40)*q) := by
          apply sum_le_sum
          intro i _
          have step := (class_bound c) hp hW h4 ((data c).half_nonempty hne) i f h
          simp_rw [sum_mul,cmp_expect_sum,mul_sum] at step
          apply step.trans_eq
          dsimp only [q,Cuts.SpecData.halfLaw]
          ring
       _ ≤ 4540*((21/40)*q) := by
          rw [←sum_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast (price c)) (mul_nonneg (by norm_num) hq)
       _ ≤ 2385*q := by linarith
       _ = _ := by dsimp only [q]; rw [inv_pow,Real.sq_sqrt (Nat.cast_nonneg p)]; ring

end Sarkozy.RecordInduction.UpperPrime.Chamber.Certificate
