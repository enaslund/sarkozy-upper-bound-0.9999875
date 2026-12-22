module

public import Supplement.SelectedUpperFEPartition
public import Supplement.SelectedUpperFENonstar

/-! The finite FE22 cylinders bound the complete nonstar operator by
350/p throughout the upper range. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.FE.Certificate

open Finset Sarkozy.Labellings Sarkozy.Extraction Sarkozy.ExtractionK Sarkozy.SpectralD

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem occupancy_price (i : Row) :
    cmpOc D.halfGraph (free i) (witV (W i)) (witW (W i)) (X i) (Y i) ≤ 1728 := by
  have hb : ∀ j : Row, ∀ k : Site, cmpHx (free j) k ≤ 2 ∧ cmpHz (free j) k ≤ 2 := by
    decide +kernel
  have hx (k : Site) := (hb i k).1
  have hz (k : Site) := (hb i k).2
  have hsum (S : Finset Site) (e : Site → ℕ) (he : ∀ k, e k ≤ 4) :
      ∑ k ∈ S, (2:ℝ)^(e k)*av (nbrCount D.halfGraph S k) ≤ 432 := by
    have hC : (S.card : ℝ) ≤ 9 := by exact_mod_cast (card_le_univ S).trans_eq half_card
    calc _ ≤ ∑ _k ∈ S, (16:ℝ)*3 := by
             apply sum_le_sum
             intro k _
             have hd := (coverRow_nbrCount_le D.halfGraph S k).trans (half_degree k)
             have hav : av (nbrCount D.halfGraph S k) ≤ 3 := by
               generalize nbrCount D.halfGraph S k = m at hd ⊢
               interval_cases m <;> norm_num [av]
             exact mul_le_mul ((pow_le_pow_right₀ (by norm_num) (he k)).trans (by norm_num)) hav
               (by unfold av; positivity [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := nbrCount D.halfGraph S k + 1)]) (by norm_num)
         _ = (S.card:ℝ)*(16*3) := by rw [sum_const,nsmul_eq_mul]
         _ ≤ 432 := by linarith
  have hrow (k : Site) := half_degree k
  unfold cmpOc
  apply (add_le_add (add_le_add (add_le_add (hsum _ _ (fun k => (hx k).trans (by norm_num)))
    (hsum _ _ (fun k => by have := hx k; have := hrow k; omega)))
    (hsum _ _ (fun k => (hz k).trans (by norm_num))))
    (hsum _ _ (fun k => by have := hz k; have := hrow k; omega))).trans
  norm_num

variable {p : ℕ} [Fact p.Prime]

private theorem class_bound (hp : 2^46 ≤ p) (hW : WeilBound (ZMod p)) (h4 : FourCycleBound p)
    (hne : (injLabellings (ZMod p) D.halfGraph).Nonempty) (i : Row)
    (f h : (Site → ZMod p) → ℝ) :
    |(graphLaw D.halfGraph hne).expect (fun x => f x * (graphLaw D.halfGraph hne).expect
      (fun y => (∑ S ∈ family i, ∏ e ∈ S, chiPair D.sgn e x y) * h y))| ≤
      ((table[i].twicePrice:ℝ)*(9/16))*(Real.sqrt p)⁻¹^2 *
        Real.sqrt ((graphLaw D.halfGraph hne).expect (fun x => f x^2)) *
        Real.sqrt ((graphLaw D.halfGraph hne).expect (fun x => h x^2)) := by
  have hbound := extraction_compressed_class_two (by omega) h4 hW D.halfGraph D.sgn
    (fun j k => by unfold Cuts.SpecData.sgn; split_ifs <;> simp) D.sgn_antisymm hne half_card.le
    (ehat := 1/1000) (fun j => by simpa only [ZMod.card,Nat.cast_ofNat] using count_error hp j)
    (by norm_num) full_degree allEdges (P i) (A i) (fun e he => (mem_filter.mp (cross_eq ▸ he : e ∈ D.crossPairs)).2)
    (data_checks i) (W i) (witness i) (X i) (Y i) (cover i) f h
  rw [no_cycle i,pow_zero,one_mul] at hbound
  simp only [ZMod.card] at hbound
  apply hbound.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  have hcost := cost_checks i
  let k := cmpEx D.halfGraph (free i) (witV (W i)) (witW (W i)) (X i) (Y i)
  have hs : Real.sqrt ((2:ℝ)^k) ≤ table[i].twicePrice/2 := by
    have hNat : 4*2^k ≤ table[i].twicePrice^2 :=
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hcost.1)).trans hcost.2
    have hR : (4:ℝ)*2^k ≤ (table[i].twicePrice:ℝ)^2 := by exact_mod_cast hNat
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by linarith⟩
  have hg : 0 ≤ cmpGamma (p:ℝ) 9 4 := cmpGamma_nonneg _ _ _
  have harg := mul_le_mul_of_nonneg_left (occupancy_price i) hg
  have hex : Real.exp (cmpGamma (p:ℝ) 9 4 * cmpOc D.halfGraph (free i) (witV (W i)) (witW (W i)) (X i) (Y i)) ≤ 100/99 := by
    apply exp_small (harg.trans _)
    unfold cmpGamma
    norm_num only [Nat.cast_ofNat]
    have hr2 := pow_le_pow_left₀ (inv_nonneg.mpr (Real.sqrt_nonneg p)) (rate hp) 2
    linarith [rate hp]
  have hL : 0 ≤ cmpLambda0 D.halfGraph D.sgn p 9 (1/1000) 2 := by
    unfold cmpLambda0
    apply div_nonneg (by positivity)
    apply mul_nonneg (by positivity)
    exact prod_nonneg fun j _ => by norm_num only [Nat.cast_ofNat]; linarith [count_error hp j]
  calc _ ≤ (Real.sqrt (p:ℝ))⁻¹^2 * ((table[i].twicePrice:ℝ)/2) * (11/10) * (100/99) :=
           mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hs (sq_nonneg _)) (lambda hp) hL (by positivity))
             hex (Real.exp_pos _).le (by positivity)
       _ = ((table[i].twicePrice:ℝ) * (5/9))*(Real.sqrt (p:ℝ))⁻¹^2 := by ring
       _ ≤ ((table[i].twicePrice:ℝ) * (9/16))*(Real.sqrt (p:ℝ))⁻¹^2 :=
         mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by norm_num) (Nat.cast_nonneg _)) (sq_nonneg _)

theorem nonstar_count (hp : 2^46 ≤ p) (hW : WeilBound (ZMod p)) (h4 : FourCycleBound p)
    (hne : (injLabellings (ZMod p) D.G).Nonempty) (v : EuclideanSpace ℝ (Site → ZMod p)) :
    ‖Cx.nsOp D hne v‖ ≤ (350/(p:ℝ))*‖v‖ := by
  have hk : Cx.nsKer (p := p) D = fun x y => ∑ i : Row, ∑ S ∈ family i, ∏ e ∈ S, chiPair D.sgn e x y := by
    funext x y
    rw [Cx.nsKer_eq,cross_eq,←exhaustive,sum_biUnion disjoint_classes]
  unfold Cx.nsOp
  rw [hk]
  apply Cx.kernelOp_norm_le_of_bilinear _ _ (by positivity) _ v
  intro f h
  let q := (Real.sqrt (p:ℝ))⁻¹^2 * Real.sqrt ((D.halfLaw hne).expect (fun x => f x^2)) *
    Real.sqrt ((D.halfLaw hne).expect (fun x => h x^2))
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  simp_rw [sum_mul,cmp_expect_sum,mul_sum]
  rw [cmp_expect_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  calc _ ≤ ∑ i : Row, (table[i].twicePrice:ℝ)*((9/16)*q) := by
          apply sum_le_sum
          intro i _
          have step := class_bound hp hW h4 (D.half_nonempty hne) i f h
          simp_rw [sum_mul,cmp_expect_sum,mul_sum] at step
          apply step.trans_eq
          dsimp only [q,Cuts.SpecData.halfLaw]
          ring
       _ ≤ 610*((9/16)*q) := by
          rw [←sum_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast price) (mul_nonneg (by norm_num) hq)
       _ ≤ 350*q := by linarith
       _ = _ := by dsimp only [q]; rw [inv_pow,Real.sq_sqrt (Nat.cast_nonneg p)]; ring

end Sarkozy.RecordInduction.UpperPrime.FE.Certificate
