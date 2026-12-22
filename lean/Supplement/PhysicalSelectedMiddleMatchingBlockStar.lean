module

public import Supplement.PhysicalSelectedMiddleMatchingTensorStar
public import Supplement.PhysicalSelectedMiddleMatchingLeadNorm

/-! Actual matching graph on every physical block. Its skew is the sum of
the crossed Paley stars on singleton prime sectors, with printed leading
coefficient and remainder at most `10 r³`. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.MatchingStar
open Finset Matrix Sarkozy.IndexSupport Sarkozy.Mixing Sarkozy.NormBoundsPaper2 Sarkozy.NormBoundsPaper3 Sarkozy.MiddleComparison Sarkozy.SignedGram Sarkozy.OpsCore

variable {I : Type} [Fintype I] [DecidableEq I] (pr : I→ℕ) [∀i, Fact (pr i).Prime]

noncomputable def blockLead (u v : (∀i,Triple (pr i))→ℝ) :=
  singForm (fun i=>m3 (pr i)) (fun _=>((0,0),0)) (fun _=>lead) u v

/-- Actual lower and upper sectors on a finite physical prime block, using
only its lower endpoint, prime and mod-four facts and the graph support. -/
theorem block_star (hE : ∀i,(eSet (F:=ZMod (pr i))).Nonempty) (h3 : ∀ i,pr i%4=3)
    {b : ℝ} (hb : 256 ≤ b) (hbp : ∀i,b ≤ (pr i:ℝ)) (u v : (∀i,Triple (pr i))→ℝ) :
    let m := fun i=>m3 (pr i)
    let P := fun i=>P3 (hE i)
    let r := 1/Real.sqrt b
    let N := Real.sqrt (ip m u u)*Real.sqrt (ip m v v)
    |chg P P (1/2) (-1/2) 0 u v-blockLead pr u v| ≤ 10*r^3*N ∧
      |blockLead pr u v| ≤ (r/(1-1/b))*N := by
  let m := fun i=>m3 (pr i)
  let P := fun i=>P3 (hE i)
  let r := 1/Real.sqrt b
  have hp i : 256 ≤ pr i := by exact_mod_cast (hb.trans (hbp i))
  have hp7 i : 7 ≤ pr i := by have := hp i;omega
  have hp3 i : 3 ≤ pr i := by have := hp i;omega
  have hpr i := reciprocal_rates hb (hbp i)
  have hb0 : 0<b := by linarith
  have ht : 0<r := one_div_pos.mpr (Real.sqrt_pos.mpr hb0)
  have hb16 : 16 ≤ Real.sqrt b := by nlinarith only [Real.sq_sqrt hb0.le,Real.sqrt_nonneg b,hb]
  have hsmall : r ≤ 1/16 := one_div_le_one_div_of_le (by norm_num) hb16
  have hm i := m3_nonneg (hp3 i)
  have hm1 i := sum_m3 (hp3 i)
  have hc : IsCoupling m P := ⟨fun i=>P3_row (hE i) (hp7 i) (h3 i),fun i=>P3_col (hE i) (hp7 i) (h3 i)⟩
  have hpn i := P3_nonneg (hE i)
  have hρ i : CentredNorm (m i) (P i) ((3/2)*r) := by
    apply centredNorm_mono (hm i) (P3_centred (hE i) (hp7 i) (h3 i)) (rhoE_nonneg _)
    exact (prime_rates (hp i)).2.trans (by simpa only [div_eq_mul_inv,one_mul,r] using mul_le_mul_of_nonneg_left (hpr i).2.2.1 (by norm_num : (0:ℝ) ≤ 3/2))
  have hσ i : CentredNorm (m i) (symM (P i)) ((10/3)*r^2) := by
    have hd := den_pos (p:=pr i) (hp3 i)
    apply centredNorm_mono (hm i) (symP_centred (hE i) (hp7 i) (h3 i)) (by unfold symRate;positivity)
    exact (prime_rates (hp i)).1.trans (by simpa only [div_eq_mul_inv,one_mul,r] using mul_le_mul_of_nonneg_left (hpr i).2.2.2.1 (by norm_num : (0:ℝ) ≤ 10/3))
  have hs i (f g : Triple (pr i)→ℝ) (hf : ∑a,m i a*f a=0) (hg : ∑a,m i a*g a=0) :
      |chg1 (P i) (P i) (1/2) (-1/2) 0 f g-lead f g| ≤ (10*r^3)*Real.sqrt (∑a,m i a*f a^2)*Real.sqrt (∑a,m i a*g a^2) := by
    apply (physical_prime_remainder (hE i) (by have :=hp i;omega) (h3 i) f g hf hg).trans
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    have h := mul_le_mul_of_nonneg_left (hpr i).2.2.2.2.1 (by norm_num : (0:ℝ) ≤ 5)
    change 5*(1/((pr i:ℝ)*Real.sqrt (pr i))) ≤ 5*r^3 at h
    rw [←mul_one_div]
    linarith only [h,pow_nonneg ht.le 3]
  have hden : 0<1-1/b := by rw [sub_pos,div_lt_one hb0];linarith
  have hL := singForm_le hm hm1 (fun _=>((0,0),0)) (fun _=>lead) (fun _=>lead_zero) (div_nonneg ht.le hden.le)
    (fun i f g hf hg=>(prime_lead_norm (hp3 i) (h3 i) f g hf hg).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hpr i).2.2.2.2.2 (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))) u v
  have hR := tensor_skew_star hm hm1 hc hpn (by positivity) (by linarith : (3/2)*r ≤ 1) (by positivity) hρ hσ
    (by positivity : 0 ≤ 10*r^3) (by ring_nf;exact le_rfl) (by nlinarith only [pow_nonneg ht.le 3])
    (fun _=>lead) (fun _=>lead_zero) hs (fun _=>((0,0),0)) u v
  constructor
  · simpa only [blockLead,mul_assoc,m,P,r] using hR
  · simpa only [blockLead,mul_assoc,m,r] using hL

end Sarkozy.RecordInduction.Selected.Repair.MatchingStar
