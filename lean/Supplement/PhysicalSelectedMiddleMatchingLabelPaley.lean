module

public import Supplement.PhysicalSelectedMiddleMatchingBlockKernel
public import Supplement.PhysicalSelectedMiddleMatchingNativeStar
public import Sarkozy.OpsFeature.Edge34Prime

/-! Contraction of the normalized signed Paley kernel of an actual complete
matching label. All its one-prime summands act on orthogonal singleton sectors. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.MatchingStar
open Finset Matrix Sarkozy.IndexSupport Sarkozy.Mixing Sarkozy.OpsFeature Sarkozy.OpsCore Sarkozy.NormBoundsPaper2
  Sarkozy.NormBoundsPaper3 Sarkozy.SignedGram Sarkozy.PartV Sarkozy.BlockSpecPaper Sarkozy.CancellationSteps
  Sarkozy.MainAnchor Sarkozy.FirstStagePaper Sarkozy.JointRows.PaleyGauss
open scoped BigOperators

set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

noncomputable def singleU (p : ℕ) (_ : ZMod p) : ℝ := 1/(p:ℝ)
noncomputable def singleP (p : ℕ) [Fact p.Prime] : Matrix (ZMod p) (ZMod p) ℝ :=
  fun x y=>(singleU p x*singleU p y)*chiR p (y-x)

theorem singleU_one {p : ℕ} [Fact p.Prime] : (∑x : ZMod p,singleU p x)=1 := by
  simp only [singleU,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  rw [mul_one_div_cancel (by exact_mod_cast (Fact.out : p.Prime).ne_zero)]

private theorem singleP_rows {p : ℕ} [Fact p.Prime] (h3 : p%4=3) :
    (∀x,∑y,singleP p x y=0) ∧ (∀y,∑x,singleP p x y=0) := by
  have hp : ringChar (ZMod p) ≠ 2 := ringChar_ne_two h3
  have h x : (∑y,chiR p (y-x))=0 := by unfold chiR;exact_mod_cast Sarkozy.TraceMixing.sum_chi_shift hp x
  have ht x y : singleP p x y= -singleP p y x := by
    have hh : chiR p (y-x)= -chiR p (x-y) := (congrArg (chiR p) (neg_sub x y).symm).trans (chiR_neg h3 _)
    simp only [singleP,singleU,hh,mul_neg]
  have hr x : (∑y,singleP p x y)=0 := by simp only [singleP,singleU,←mul_sum,h,mul_zero]
  refine ⟨hr,fun y=>?_⟩
  calc _ = ∑x,-singleP p y x := sum_congr rfl fun x _=>ht x y
       _ = 0 := by rw [sum_neg_distrib,hr,neg_zero]

/-- The unnormalized density chi has L²(uniform) operator norm at most
`1/√p`, a consequence of the exact Paley correlation identity. -/
theorem singleP_bound {p : ℕ} [Fact p.Prime] (h3 : p%4=3) (f g : ZMod p→ℝ) :
    |f ⬝ᵥ (singleP p*ᵥ g)| ≤ (1/Real.sqrt p)*Real.sqrt (∑x,singleU p x*f x^2)*Real.sqrt (∑x,singleU p x*g x^2) := by
  have hp0 : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hr := Real.sqrt_pos.mpr hp0
  have h := abs_paleyForm_le (ringChar_ne_two h3) (by simpa only [ZMod.card] using h3) f g
  rw [ZMod.card] at h
  have he : f ⬝ᵥ (singleP p*ᵥ g)=(1/(p:ℝ))^2*paleyForm f g := by
    simp only [singleP,singleU,paleyForm,chiR,Matrix.mulVec,dotProduct,mul_sum]
    exact sum_congr rfl fun _ _=>sum_congr rfl fun _ _=>by ring
  have hw : 0 ≤ 1/(p:ℝ) := (one_div_pos.mpr hp0).le
  rw [he,abs_mul,abs_of_nonneg (sq_nonneg _)]
  have H := mul_le_mul_of_nonneg_left h (sq_nonneg (1/(p:ℝ)))
  refine H.trans_eq ?_
  simp only [singleU,←mul_sum,Real.sqrt_mul hw,Real.sqrt_div (by norm_num : (0:ℝ) ≤ 1),Real.sqrt_one]
  field_simp [hr.ne',hp0.ne']
  rw [show (Real.sqrt p)^4=(p:ℝ)^2 by rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt hp0.le]]

noncomputable def labelKernel (b : Blk) (x y : MatchingPair.Label b) : ℝ :=
  (∑k,chiR (primes b k) (y k-x k))/radius b

noncomputable def labelOp (b : Blk) (g : MatchingPair.Label b→ℝ) (x : MatchingPair.Label b) : ℝ :=
  MatchingPair.base b (fun y=>labelKernel b x y*g y)

theorem base_weights (b : Blk) (f : MatchingPair.Label b→ℝ) :
    MatchingPair.base b f=∑x,prodW (fun i=>singleU (primes b i)) x*f x := by
  unfold MatchingPair.base
  have he : (fun k=>Sarkozy.OpsFeature.unifL (F:=fun k=>ZMod (primes b k)) k)=(fun k=>singleU (primes b k)) := by
    funext k x
    unfold Sarkozy.OpsFeature.unifL singleU
    rw [ZMod.card]
  rw [he]

theorem label_bilinear (b : Blk) (f g : MatchingPair.Label b→ℝ) :
    |MatchingPair.base b (fun x=>f x*labelOp b g x)| ≤
      Real.sqrt (MatchingPair.base b (fun x=>f x^2))*Real.sqrt (MatchingPair.base b (fun y=>g y^2)) := by
  let m k := singleU (primes b k)
  let Q k := singleP (primes b k)
  let x₀ : MatchingPair.Label b := fun _=>0
  let A := singForm m x₀ (fun k a c=>a ⬝ᵥ (Q k*ᵥ c)) f g
  have h3 k : primes b k%4=3 := (blockPrimes_mod_ge b k).1
  have hm k a : 0 ≤ m k a := by dsimp [m,singleU];positivity
  have ht k : (1/Real.sqrt (primes b k:ℝ)) ≤ radius b :=
    (reciprocal_rates (actual_prime_floor b) (by exact_mod_cast blockLeast_le b k)).2.2.1
  have H := singForm_le hm (fun _=>singleU_one) x₀ (fun k a c=>a ⬝ᵥ (Q k*ᵥ c)) (fun _=>by simp)
    (radius_pos b).le (fun k a c _ _=>(singleP_bound (h3 k) a c).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (ht k) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))) f g
  have hIP (z : MatchingPair.Label b→ℝ) : ip m z z=MatchingPair.base b (fun x=>z x^2) := by
    simp only [ip,Matrix.mulVec_diagonal,dotProduct,base_weights,pow_two,m]
    exact sum_congr rfl fun _ _=>by ring
  change |A| ≤ radius b*Real.sqrt (ip m f f)*Real.sqrt (ip m g g) at H
  have hA := singleton_sum_kernel m (fun k x y=>chiR (primes b k) (y-x)) (fun _=>singleU_one)
    (fun k=>(singleP_rows (h3 k)).1) (fun k=>(singleP_rows (h3 k)).2) x₀ f g
  change A=_ at hA
  have e : MatchingPair.base b (fun x=>f x*labelOp b g x)=A/radius b := by
    rw [hA]
    simp only [labelOp,labelKernel,base_weights,div_eq_mul_inv,mul_sum,sum_mul,m]
    exact sum_congr rfl fun _ _=>sum_congr rfl fun _ _=>sum_congr rfl fun _ _=>by ring
  rw [e,abs_div,abs_of_pos (radius_pos b),div_le_iff₀ (radius_pos b)]
  rw [hIP,hIP] at H
  exact H.trans_eq (by ring)

end Sarkozy.RecordInduction.Selected.Repair.MatchingStar
