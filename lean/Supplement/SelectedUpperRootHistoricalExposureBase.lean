module

public import Supplement.SelectedUpperRootHistoricalExposureGates
public import Supplement.SelectedUpperRootHistoricalExposure
public import Sarkozy.ProbabilityConstructions

/-! Before imposing any of the new signs, the only loss is that the
new value may coincide with one of the at most 72 existing labels. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.RootFrame.Exposure
open Finset Sarkozy.Labellings Sarkozy.Spectral Sarkozy.SpectralC Sarkozy.SpectralD
attribute [local instance] Classical.propDecidable
variable {W : Type*} [Fintype W] [DecidableEq W] {p : ℕ} [Fact p.Prime]

theorem fraction_expect (G : OrientedGraph W) (L : Finset W) (x : W→ZMod p) (k : W) (A T : Finset W)
    [Nonempty (pinned G L x A)] (a : ZMod p) :
    fraction G L x k A T a=(FiniteLaw.uniform (pinned G L x A)).expect
      (fun z=>if Gate G k A T z.val a then 1 else 0) := by
  classical
  unfold fraction
  rw [FiniteLaw.expect_uniform,Fintype.card_coe]
  congr 1
  exact (sum_attach _ (fun z=>if Gate G k A T z a then (1:ℝ) else 0)).symm

theorem fraction_le_one (G : OrientedGraph W) (L : Finset W) (x : W→ZMod p) (k : W) (A T : Finset W)
    [Nonempty (pinned G L x A)] (a : ZMod p) : fraction G L x k A T a≤1 := by
  classical
  rw [fraction_expect]
  exact FiniteLaw.expect_le_const _ fun _=>by split_ifs <;> norm_num

omit [Fact p.Prime] in
private theorem hit_prob (A : Finset (ZMod p)) [Nonempty A] (B : Finset (ZMod p)) :
    (FiniteLaw.uniform A).expect (fun a=>if a.val∈B then (1:ℝ) else 0)≤(B.card:ℝ)/A.card := by
  rw [FiniteLaw.expect_uniform,Fintype.card_coe]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have e : (∑ a : A,if a.val∈B then (1:ℝ) else 0) = ∑ a∈A,if a∈B then 1 else 0 := sum_attach A (fun a=>if a∈B then (1:ℝ) else 0)
  rw [e,sum_ite_mem, sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast card_le_card (inter_subset_right : A∩B⊆B)

/-- L² cost of the initial avoidance of all occupied labels. -/
theorem base (G : OrientedGraph W) (L : Finset W) (x : W→ZMod p) (k : W) (A : Finset W)
    [Nonempty (pinned G L x A)] (Φ : Finset (ZMod p)) [Nonempty Φ] (hn : A.card≤72)
    (hΦ : (p:ℝ)≤1025*Φ.card) :
    l2 (FiniteLaw.uniform Φ) (fun a=>fraction G L x k A ∅ a.val-1)≤300*rp p := by
  classical
  let ν := FiniteLaw.uniform (pinned G L x A)
  let μ := FiniteLaw.uniform Φ
  let hit := fun (a : Φ) (z : pinned G L x A)=>if a.val∈A.image z.val then (1:ℝ) else 0
  have he (a : Φ) : fraction G L x k A ∅ a.val-1 = -(ν.expect (hit a)) := by
    rw [fraction_expect]
    change ν.expect _-1=_
    have hh : ν.expect (fun z=>if Gate G k A ∅ z.val a.val then (1:ℝ) else 0)+ν.expect (hit a)=1 := by
      rw [←FiniteLaw.expect_add]
      apply Eq.trans _ (ν.expect_const 1)
      apply ν.expect_congr
      intro z
      have eg : Gate G k A ∅ z.val a.val ↔ a.val∉A.image z.val := by simp only [Gate,notMem_empty,false_implies,implies_true,and_true]
      simp only [eg,hit]
      by_cases hh : a.val∈A.image z.val <;> simp only [hh,not_true_eq_false,not_false_eq_true,ite_true,ite_false,zero_add,add_zero]
    linarith
  have hdom (a : Φ) : (fraction G L x k A ∅ a.val-1)^2 ≤ ν.expect (hit a) := by
    rw [he,neg_sq]
    apply (ν.mean_sq_le_second_moment _).trans_eq
    apply ν.expect_congr
    intro z
    dsimp only [hit]
    split_ifs <;> norm_num
  have h := μ.expect_mono hdom
  rw [Spectral.expect_comm] at h
  have hp0 : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hA : (0:ℝ)<Φ.card := by linarith
  have hh := ν.expect_le_const (C:=(72:ℝ)/Φ.card) (fun z : pinned G L x A=>
    (hit_prob Φ (A.image z.val)).trans (div_le_div_of_nonneg_right (by exact_mod_cast card_image_le.trans hn) hA.le))
  have hh' : (72:ℝ)/Φ.card ≤ (300*rp p)^2 := by
    rw [mul_pow,rp_sq,←div_eq_mul_inv,div_le_div_iff₀ hA hp0]
    linarith
  apply (abs_le_of_sq_le_sq' (b:=300*rp p) _ (mul_nonneg (by norm_num) rp_nonneg)).2
  rw [l2_sq]
  exact (h.trans hh).trans hh'

end Sarkozy.RecordInduction.UpperPrime.RootFrame.Exposure
