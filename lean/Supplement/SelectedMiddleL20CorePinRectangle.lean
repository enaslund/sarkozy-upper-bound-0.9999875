module

public import Supplement.SelectedMiddleL20CorePinCharts

/-! The reduced three-by-two cross rectangle, including its actual signs
and its connection to the original Rk at any of the four core pins. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Protected.CorePin
open Finset Sarkozy.Cuts Sarkozy.Recentering Sarkozy.SpectralC.TwoLabel Sarkozy.L20Cap

variable {p : ℕ} [Fact p.Prime]

noncomputable def sign (i : Fin 4) (M : Mask) :=
  (∏ k∈M.1,sgn (i.succAbove k))*(∏ k∈M.2,sgn (i.succAbove k))

private theorem product_abs (i : Fin 4) (S : Finset (Fin 3)) : |∏ k∈S,sgn (i.succAbove k)|=1 := by
  rw [abs_prod]
  apply prod_eq_one; intro k _
  have h (j : Fin 4) : |sgn j|=1 := by fin_cases j <;> norm_num [sgn]
  exact h _

theorem sign_abs (i : Fin 4) (M : Mask) : |sign i M|=1 := by
  rw [sign,abs_mul,product_abs,product_abs,one_mul]

noncomputable def mono (M : Mask) (x : Fin 3→ZMod p) (u v : ZMod p) :=
  (∏ k∈M.1,chi (u-x k))*(∏ k∈M.2,chi (v-x k))

/-- The exact 64-mask expansion after removing both factors incident
to the pinned core label from the old rectangle. -/
theorem rectangle (i : Fin 4) (C : CoreT (ZMod p)) (b : PairT (ZMod p)) :
    Rk C b=((1+sgn i*chi (b.val.1-C.val i))*(1+sgn i*chi (b.val.2-C.val i)))*
      ∑ M : Mask, sign i M*mono M (i.removeNth C.val) b.val.1 b.val.2 := by
  unfold Rk Kz
  rw [Fin.prod_univ_succAbove (fun j => 1+sgn j*chi (b.val.1-C.val j)) i,
    Fin.prod_univ_succAbove (fun j => 1+sgn j*chi (b.val.2-C.val j)) i]
  rw [prod_one_add,prod_one_add,powerset_univ,Fintype.sum_prod_type]
  have hs : (∑ S : Finset (Fin 3), ∏ k∈S,sgn (i.succAbove k)*chi (b.val.1-C.val (i.succAbove k)))*
      (∑ T : Finset (Fin 3), ∏ k∈T,sgn (i.succAbove k)*chi (b.val.2-C.val (i.succAbove k))) =
      ∑ S,∑ T,sign i (S,T)*mono (S,T) (i.removeNth C.val) b.val.1 b.val.2 := by
    rw [sum_mul_sum]; apply sum_congr rfl; intro S _
    apply sum_congr rfl; intro T _
    simp only [sign,mono,Fin.removeNth_apply,prod_mul_distrib]; ring
  rw [←hs]; ring

def stars := (univ.erase ((∅,∅) : Mask)) \ nonstars

theorem stars_size : stars.card=17 := by decide +kernel

theorem mask_partition : (univ : Finset Mask)=insert (∅,∅) (stars∪nonstars) ∧
    Disjoint stars nonstars ∧ (∅,∅)∉stars∪nonstars := by decide +kernel

/-- Full independent-square input extended by zero on its duplicate label. -/
noncomputable def liftPair (f : PairT (ZMod p)→ℝ) (u v : ZMod p) :=
  if h : u=v then 0 else f ⟨(u,v),h⟩

variable [Nonempty (PairT (ZMod p))]

theorem pair_full (f : PairT (ZMod p)→ℝ) :
    ((fieldLaw p).product (fieldLaw p)).expect (fun z => liftPair f z.1 z.2) =
      (1-(p:ℝ)⁻¹)*(pairLaw (F:=ZMod p)).expect f := by
  classical
  have hd (s : ZMod p) : liftPair f s s=0 := by simp [liftPair]
  have H := pairLaw_expect (fun z : ZMod p×ZMod p => liftPair f z.1 z.2)
  have he (b : PairT (ZMod p)) : liftPair f b.val.1 b.val.2=f b := by simp [liftPair,b.property]
  simp only [he,hd,ZMod.card,sum_const_zero,sub_zero] at H
  rw [H,FiniteLaw.expect_product]
  simp only [fieldLaw,FiniteLaw.expect_uniform,ZMod.card,←sum_div]
  have hp : (1:ℝ)<p := by exact_mod_cast (Fact.out (p:=p.Prime)).one_lt
  have hpp : (p:ℝ)-1≠0 := by linarith
  have hp0 : (p:ℝ)≠0 := by linarith
  field_simp [hpp,hp0]

theorem lift_energy (f : PairT (ZMod p)→ℝ) :
    nrm ((fieldLaw p).product (fieldLaw p)) (fun z => liftPair f z.1 z.2)^2 =
      (1-(p:ℝ)⁻¹)*nrm pairLaw f^2 := by
  rw [nrm_sq_expect,nrm_sq_expect,←pair_full (fun b => f b^2)]
  apply FiniteLaw.expect_congr; intro z
  by_cases h : z.1=z.2 <;> simp [liftPair,h]

theorem lift_action (M : Mask) (x : Fin 3→ZMod p) (f : PairT (ZMod p)→ℝ) :
    starProduct M.1 M.2 (liftPair f) x=(1-(p:ℝ)⁻¹)*
      pairLaw.expect (fun b => mono M x b.val.1 b.val.2*f b) := by
  rw [←pair_full (fun b => mono M x b.val.1 b.val.2*f b),FiniteLaw.expect_product]
  unfold starProduct
  apply FiniteLaw.expect_congr; intro u
  apply FiniteLaw.expect_congr; intro v
  by_cases h : u=v <;> simp only [liftPair,h,↓reduceDIte,mul_zero,mono,chi,SpectralC.chiRe]

/-- The sum of the 46 actual signed monomials on the admissible core and
distinct private pair, with coordinate i removed. -/
noncomputable def nonstarKernel (i : Fin 4) (C : CoreT (ZMod p)) (b : PairT (ZMod p)) :=
  ∑ M∈nonstars,sign i M*mono M (i.removeNth C.val) b.val.1 b.val.2

variable [Nonempty (CoreT (ZMod p))]

/-- The 92q part of δ_c for each of the sixteen choices of core pins, using
the true pinned-core output law and the uniform distinct private pair. -/
theorem physical_nonstars (h3 : p%4=3) (h7 : 7<p) (four : Target.FourCycle)
    (i : Fin 4) (t : ZMod p) (f : PairT (ZMod p)→ℝ) :
    nrm (pinned h3 i t) (recOp pairLaw (nonstarKernel i) f)^2 ≤
      coreCubeDensity p*(92*(p:ℝ)⁻¹)^2/(1-(p:ℝ)⁻¹)*nrm pairLaw f^2 := by
  let W (x : Fin 3→ZMod p) := ∑ M∈nonstars,sign i M*masked M (liftPair f) x
  let m : ℝ := 1-(p:ℝ)⁻¹
  have mpos : 0 < m := by
    have hp : (1:ℝ)<p := by exact_mod_cast (Fact.out (p:=p.Prime)).one_lt
    exact sub_pos.mpr ((inv_lt_one₀ (by linarith)).mpr hp)
  have map_eq (C : CoreT (ZMod p)) : W (i.removeNth C.val)=m*recOp pairLaw (nonstarKernel i) f C := by
    have hC : Function.Injective (i.removeNth C.val) := C.property.1.comp Fin.succAbove_right_injective
    unfold W recOp nonstarKernel
    simp only [masked,hC,↓reduceIte,lift_action,sum_mul]
    rw [Sarkozy.Peyre.expect_sum _ nonstars (fun M b => sign i M*mono M (i.removeNth C.val) b.val.1 b.val.2*f b),mul_sum]
    apply sum_congr rfl; intro M _
    simp_rw [mul_assoc,FiniteLaw.expect_const_mul]
    dsimp only [m]; ring
  have h := nonstar_norm (by omega : p≠2) four (sign i) (fun M => (sign_abs i M).le)
    (liftPair f) (fun s => by simp [liftPair])
  have hs := pow_le_pow_left₀ (nrm_nonneg _ _) h 2
  rw [mul_pow,nrm_sq_expect,lift_energy] at hs
  have H := pinned_comparison h3 h7 i t (fun x => W x^2) (fun x => sq_nonneg (W x))
  rw [show (pinned h3 i t).expect (fun C => W (i.removeNth C.val)^2)=
      m^2*nrm (pinned h3 i t) (recOp pairLaw (nonstarKernel i) f)^2 from by
    simp_rw [map_eq,mul_pow]; rw [FiniteLaw.expect_const_mul,nrm_sq_expect]] at H
  have hall := H.trans (mul_le_mul_of_nonneg_left hs (coreCubeDensity_pos h7).le)
  change m^2* _ ≤ coreCubeDensity p*((92*(p:ℝ)⁻¹)^2*(m*nrm pairLaw f^2)) at hall
  change _≤coreCubeDensity p*(92*(p:ℝ)⁻¹)^2/m*nrm pairLaw f^2
  rw [div_mul_eq_mul_div,le_div_iff₀ mpos]
  apply le_of_mul_le_mul_left _ mpos
  nlinarith only [hall]

end Sarkozy.RecordInduction.MiddleRoot.L20.Protected.CorePin
