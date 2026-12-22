module

public import Supplement.SelectedUpperFEGeometry
public import Sarkozy.UpperReference.UpperStars

/-! A collision at FE22 pins a pair of sites. Its half-law probability
is exactly (1/p) for each pair, by the uniform one-site marginal. -/
@[expose] public section

namespace Sarkozy.RecordInduction.UpperPrime.FE

open Finset Sarkozy.Labellings Sarkozy.SpectralD

variable {p : ℕ} [Fact p.Prime]
private noncomputable def pins (x y : D.cut.Half → ZMod p) : ℝ :=
  ∑ i, ∑ j, if y j = x i then 1 else 0

omit [Fact p.Prime] in
private theorem pins_symm (x y : D.cut.Half → ZMod p) : pins x y = pins y x := by
  unfold pins
  rw [sum_comm]
  simp_rw [eq_comm]

private theorem pins_row (hne : (injLabellings (ZMod p) D.G).Nonempty)
    (x : D.cut.Half → ZMod p) : (D.halfLaw hne).expect (pins x) = 81/p := by
  have h (i j : D.cut.Half) : (D.halfLaw hne).expect (fun y => if y j = x i then (1:ℝ) else 0) = 1/p := by
    exact (Cuts.graphLaw_vertex_uniform D.halfGraph (D.half_nonempty hne) j
      (fun t => if t = x i then (1:ℝ) else 0)).trans (by simp [FiniteLaw.expect_uniform,ZMod.card])
  unfold pins
  simp only [Peyre.expect_sum, h,sum_const,card_univ,nsmul_eq_mul]
  change (Fintype.card D.cut.Half:ℝ) * ((Fintype.card D.cut.Half:ℝ) * (1/p)) = _
  rw [half_card]
  push_cast
  ring

private theorem product_range (x y : D.cut.Half → ZMod p) :
    0 ≤ Cx.prodKer D x y ∧ Cx.prodKer D x y ≤ 4096 := by
  have h (e : D.cut.Half × D.cut.Half) := abs_le.mp
    (Spectral.abs_quadraticChar_le_one (Spectral.sgnF D e.1 e.2 * (y e.2-x e.1)))
  constructor
  · exact prod_nonneg fun e _ => by linarith [(h e).1]
  · calc _ ≤ ∏ _e ∈ D.crossPairs, (2:ℝ) :=
            prod_le_prod₀ (fun e _ => by linarith [(h e).1]) (fun e _ => by linarith [(h e).2])
         _ = 4096 := by rw [prod_const,cross_count]; norm_num

private theorem majorant (x y : D.cut.Half → ZMod p) :
    0 ≤ Cx.collKer D x y ∧ Cx.collKer D x y ≤ 4096 * pins x y := by
  classical
  have h0 (i j : D.cut.Half) : 0 ≤ (if y j = x i then (1:ℝ) else 0) := by split <;> norm_num
  unfold Cx.collKer
  split_ifs with hd
  · exact ⟨le_rfl,mul_nonneg (by norm_num) (sum_nonneg fun i _ => sum_nonneg fun j _ => h0 i j)⟩
  obtain ⟨a, ha, hb⟩ := not_disjoint_iff.mp hd
  obtain ⟨i, _, hi⟩ := mem_image.mp ha
  obtain ⟨j, _, hj⟩ := mem_image.mp hb
  have hj1 := single_le_sum (fun k _ => h0 i k) (mem_univ j)
  have hi1 := single_le_sum (fun k (_ : k ∈ (univ : Finset D.cut.Half)) => sum_nonneg (s:=univ) fun l _ => h0 k l) (mem_univ i)
  simp only [hj.trans hi.symm, ↓reduceIte] at hj1
  exact ⟨(product_range x y).1, (product_range x y).2.trans (by
    exact le_mul_of_one_le_right (by norm_num) (hj1.trans hi1))⟩

/-- At every prime the collision operator on the physical FE22 cut has
norm at most 331776/p. -/
theorem collision (hne : (injLabellings (ZMod p) D.G).Nonempty)
    (v : EuclideanSpace ℝ (D.cut.Half → ZMod p)) :
    ‖Cx.collOp D hne v‖ ≤ (331776/(p:ℝ)) * ‖v‖ := by
  let μ := D.halfLaw hne
  have row (x : D.cut.Half → ZMod p) : μ.expect (Cx.collKer D x) ≤ 331776/p := by
    apply (μ.expect_mono (fun y => (majorant x y).2)).trans
    rw [μ.expect_const_mul, pins_row]
    ring_nf
    rfl
  have col (y : D.cut.Half → ZMod p) : μ.expect (fun x => Cx.collKer D x y) ≤ 331776/p := by
    apply (μ.expect_mono (fun x => ((majorant x y).2.trans_eq (by rw [pins_symm])))).trans
    rw [μ.expect_const_mul, pins_row]
    ring_nf
    rfl
  apply Cx.kernelOp_norm_le_of_bilinear μ _ (by positivity) _ v
  intro f g
  have h := UpperReference.UpperStars.schur_kernel μ μ (Cx.collKer D)
    (fun x y => (majorant x y).1) row col f g
  convert h using 1
  · congr 1
    apply μ.expect_congr
    intro x
    rw [← μ.expect_const_mul]
    exact μ.expect_congr fun y => by ring
  · rw [Real.sqrt_mul_self (by positivity : (0:ℝ) ≤ 331776/(p:ℝ))]
    simp only [Recentering.nrm,Recentering.ip,pow_two]

end Sarkozy.RecordInduction.UpperPrime.FE
