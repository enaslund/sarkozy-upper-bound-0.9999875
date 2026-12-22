module

public import Supplement.SelectedUpperFL21CylinderPartition
public import Supplement.SelectedUpperFL21CylinderCosts

/-! The verified cylinder partition bounds the complete FL21 nonstar operator by 3,250,000/p. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.DoubleChamber.FL21

open Finset Sarkozy.Labellings Sarkozy.Extraction Sarkozy.ExtractionK Sarkozy.SpectralD

set_option synthInstance.maxSize 8192

variable {p : ℕ} [Fact p.Prime]

private theorem class_bound (hp : 2^46 ≤ p) (hW : WeilBound (ZMod p)) (h4 : FourCycleBound p)
    (hne : (injLabellings (ZMod p) (DoubleChamber.data .fl).halfGraph).Nonempty) (i : Row)
    (f h : (Site → ZMod p) → ℝ) :
    |(graphLaw (DoubleChamber.data .fl).halfGraph hne).expect (fun x => f x * (graphLaw (DoubleChamber.data .fl).halfGraph hne).expect
      (fun y => (∑ S ∈ family i, ∏ e ∈ S, chiPair (DoubleChamber.data .fl).sgn e x y) * h y))| ≤
      (((mult (data i):ℝ) * ((data i).twicePrice:ℝ))*(55/100))*(Real.sqrt p)⁻¹^2 *
        Real.sqrt ((graphLaw (DoubleChamber.data .fl).halfGraph hne).expect (fun x => f x^2)) *
        Real.sqrt ((graphLaw (DoubleChamber.data .fl).halfGraph hne).expect (fun x => h x^2)) := by
  have hbound := extraction_compressed_class_two (by omega) h4 hW (DoubleChamber.data .fl).halfGraph (DoubleChamber.data .fl).sgn
    (fun j k => by unfold Cuts.SpecData.sgn; split_ifs <;> simp) (DoubleChamber.data .fl).sgn_antisymm hne half_card.le
    (ehat := 1/1000) (fun j => by simpa only [ZMod.card,Nat.cast_ofNat] using (count_error .fl hp j).trans (by norm_num : (1/10000:ℝ) ≤ 1/1000))
    (by norm_num) (full_degree .fl) allEdges (P (data i)) (A (data i)) (fun e he => (mem_filter.mp (cross_eq ▸ he : e ∈ (DoubleChamber.data .fl).crossPairs)).2)
    (class_data i (row_sound i)) (W (data i)) (witness i (row_sound i)) (X (data i)) (Y (data i)) (cover i (row_sound i)) f h
  simp only [ZMod.card] at hbound
  apply hbound.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  let k := cmpEx (DoubleChamber.data .fl).halfGraph (F (data i)) (witV (W (data i))) (witW (W (data i))) (X (data i)) (Y (data i))
  have hcost : 4*2^k ≤ (data i).twicePrice^2 := by
    rw [show k = fee (data i) from exposure _]
    exact (row_sound i).2.2.2.2.2.2.2.2.2.2.2
  have hs : Real.sqrt ((2:ℝ)^k) ≤ (data i).twicePrice/2 := by
    have hNat := hcost
    have hR : (4:ℝ)*2^k ≤ ((data i).twicePrice:ℝ)^2 := by exact_mod_cast hNat
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by linarith⟩
  have hg : 0 ≤ cmpGamma (p:ℝ) 18 10 := cmpGamma_nonneg _ _ _
  have harg := mul_le_mul_of_nonneg_left (occupancy (data i)) hg
  have hex : Real.exp (cmpGamma (p:ℝ) 18 10 * cmpOc (DoubleChamber.data .fl).halfGraph (F (data i)) (witV (W (data i))) (witW (W (data i))) (X (data i)) (Y (data i))) ≤ 20/19 := by
    apply (Real.exp_le_exp.mpr (harg.trans (show _ ≤ (1/20:ℝ) from ?_))).trans
      ((Real.exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 1/20) (by norm_num)).trans (by norm_num))
    unfold cmpGamma
    norm_num only [Nat.cast_ofNat]
    have hr2 := pow_le_pow_left₀ (inv_nonneg.mpr (Real.sqrt_nonneg p)) (FE.rate hp) 2
    linarith [FE.rate hp]
  have hL : 0 ≤ cmpLambda0 (DoubleChamber.data .fl).halfGraph (DoubleChamber.data .fl).sgn p 18 (1/1000) 2 := by
    unfold cmpLambda0
    apply div_nonneg (by positivity)
    apply mul_nonneg (by positivity)
    exact prod_nonneg fun j _ => by norm_num only [Nat.cast_ofNat]; linarith [count_error .fl hp j]
  let a := (2:ℝ)^twoCycleCount (witnessIdx (P (data i)) (W (data i)))
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hb : a ≤ (mult (data i):ℝ) := by
    apply (CompressedSize.factor_bound (witness i (row_sound i))).trans_eq
    rw [P,count_edges]
    unfold mult countPos
    split <;> norm_num
  have step := mul_le_mul (mul_le_mul (mul_le_mul hb hs (Real.sqrt_nonneg _) (Nat.cast_nonneg _))
    (lambda .fl hp) hL (by positivity)) hex (Real.exp_pos _).le (by positivity)
  have hc : (mult (data i):ℝ)*((data i).twicePrice/2)*(103/100)*(20/19) ≤
      (mult (data i):ℝ)*(data i).twicePrice*(55/100) := by
    have hq : (0:ℝ) ≤ (mult (data i):ℝ)*(data i).twicePrice := by positivity
    linarith
  have move (a t s l e B : ℝ) (ht : 0 ≤ t) (h : a*s*l*e ≤ B) : a*t*s*l*e ≤ B*t := by
    calc _ = t*(a*s*l*e) := by ring
         _ ≤ t*B := mul_le_mul_of_nonneg_left h ht
         _ = _ := mul_comm _ _
  exact move _ _ _ _ _ _ (sq_nonneg _) (step.trans hc)

theorem nonstar_count (hp : 2^46 ≤ p) (hW : WeilBound (ZMod p)) (h4 : FourCycleBound p)
    (hne : (injLabellings (ZMod p) (DoubleChamber.data .fl).G).Nonempty) (v : EuclideanSpace ℝ (Site → ZMod p)) :
    ‖Cx.nsOp (DoubleChamber.data .fl) hne v‖ ≤ (3250000/(p:ℝ))*‖v‖ := by
  have hk : Cx.nsKer (p := p) (DoubleChamber.data .fl) = fun x y => ∑ i : Row, ∑ S ∈ family i, ∏ e ∈ S, chiPair (DoubleChamber.data .fl).sgn e x y := by
    funext x y
    rw [Cx.nsKer_eq,cross_eq,←exhaustive,sum_biUnion disjoint_classes]
  unfold Cx.nsOp
  rw [hk]
  apply Cx.kernelOp_norm_le_of_bilinear _ _ (by positivity) _ v
  intro f h
  let q := (Real.sqrt (p:ℝ))⁻¹^2 * Real.sqrt (((DoubleChamber.data .fl).halfLaw hne).expect (fun x => f x^2)) *
    Real.sqrt (((DoubleChamber.data .fl).halfLaw hne).expect (fun x => h x^2))
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  simp_rw [sum_mul,cmp_expect_sum,mul_sum]
  rw [cmp_expect_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  calc _ ≤ ∑ i : Row, ((mult (data i):ℝ) * ((data i).twicePrice:ℝ))*((55/100)*q) := by
          apply sum_le_sum
          intro i _
          have step := class_bound hp hW h4 ((DoubleChamber.data .fl).half_nonempty hne) i f h
          simp_rw [sum_mul,cmp_expect_sum,mul_sum] at step
          apply step.trans_eq
          dsimp only [q,Cuts.SpecData.halfLaw]
          ring
       _ ≤ 5700000*((55/100)*q) := by
          rw [←sum_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast price) (mul_nonneg (by norm_num) hq)
       _ ≤ 3250000*q := by linarith
       _ = _ := by dsimp only [q]; rw [inv_pow,Real.sq_sqrt (Nat.cast_nonneg p)]; ring

end Sarkozy.RecordInduction.UpperPrime.DoubleChamber.FL21
