module

public import Supplement.PhysicalSelectedMiddleMatchingLabelPaley
public import Supplement.PhysicalSelectedMiddleMatchingPairForms

/-! Tensor contraction and separate centering for the two actual complete
block-label Paley operators of a marked matching pair. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.MatchingStar
open Finset Matrix Sarkozy.IndexSupport Sarkozy.Mixing Sarkozy.OpsFeature Sarkozy.OpsCore Sarkozy.NormBoundsPaper2
  Sarkozy.NormBoundsPaper3 Sarkozy.SignedGram Sarkozy.PartV Sarkozy.BlockSpecPaper Sarkozy.CancellationSteps
  Sarkozy.MainAnchor Sarkozy.FirstStagePaper Sarkozy.JointRows.PaleyGauss MatchingPair
open scoped BigOperators

set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

theorem base_swap (b c : Blk) (f : Label b→Label c→ℝ) :
    base b (fun x=>base c (f x))=base c (fun y=>base b (fun x=>f x y)) := by
  simp only [base_uniform,←mul_sum]
  rw [sum_comm]
  ring

theorem base_mono (b : Blk) {f g : Label b→ℝ} (h : ∀x,f x≤g x) : base b f≤base b g := by
  simp only [base_uniform]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun x _=>h x) (inv_nonneg.mpr (Nat.cast_nonneg _))

theorem base_positive (b : Blk) {f : Label b→ℝ} (h : ∀x,0≤f x) : 0≤base b f := by
  rw [base_uniform]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (sum_nonneg fun x _=>h x)

theorem base_single (b : Blk) (k) (f : ZMod (primes b k)→ℝ) :
    base b (fun x=>f (x k))=1/(primes b k:ℝ)*∑z,f z := by
  have h := ip_single (m:=fun k=>singleU (primes b k)) (fun _=>singleU_one) k (fun _=>1) f
  simpa only [ip,Matrix.mulVec_diagonal,dotProduct,one_mul,mul_one,base_weights,singleU,mul_sum] using h

theorem label_rows (b : Blk) (x : Label b) : base b (labelKernel b x)=0 := by
  have hz k : (∑y,chiR (primes b k) (y-x k))=0 := by
    have hh : primes b k%4=3 := (blockPrimes_mod_ge b k).1
    unfold chiR
    exact_mod_cast Sarkozy.TraceMixing.sum_chi_shift (ringChar_ne_two hh) (x k)
  have h k : (base b fun y=>chiR (primes b k) (y k-x k))=0 := by
    rw [base_single b k (fun z=>chiR (primes b k) (z-x k)),hz,mul_zero]
  change base b (fun y=>labelKernel b x y)=0
  simp only [labelKernel,div_eq_inv_mul,base_mul,base_sum,h,mul_zero,sum_const_zero]

theorem label_cols (b : Blk) (y : Label b) : base b (fun x=>labelKernel b x y)=0 := by
  have hh (x : Label b) : labelKernel b x y= -labelKernel b y x := by
    have e k : chiR (primes b k) (y k-x k)= -chiR (primes b k) (x k-y k) :=
      (congrArg (chiR (primes b k)) (neg_sub (x k) (y k)).symm).trans (chiR_neg (blockPrimes_mod_ge b k).1 _)
    simp only [labelKernel,e,sum_neg_distrib,neg_div]
  calc _ = base b (fun x=>(-1)*labelKernel b y x) := by
         exact congrArg (base b) (funext fun x=>(hh x).trans (neg_one_mul _).symm)
       _ = 0 := by rw [base_mul,label_rows,mul_zero]

theorem labelOp_zero (b : Blk) (g : Label b→ℝ) : base b (labelOp b g)=0 := by
  unfold labelOp
  rw [base_swap]
  simp_rw [mul_comm _ (g _),base_mul,label_cols,mul_zero]
  simp only [base_uniform,sum_const_zero,mul_zero]

theorem labelOp_energy (b : Blk) (g : Label b→ℝ) :
    base b (fun x=>labelOp b g x^2) ≤ base b (fun x=>g x^2) := by
  let n := base b (fun x=>labelOp b g x^2)
  let m := base b (fun x=>g x^2)
  have hn : 0≤n := base_positive b fun _=>sq_nonneg _
  have hm : 0≤ m := base_positive b fun _=>sq_nonneg _
  have h := label_bilinear b (labelOp b g) g
  simp only [←pow_two] at h
  change |n|≤Real.sqrt n*Real.sqrt m at h
  rw [abs_of_nonneg hn] at h
  have h' := (Real.mul_self_sqrt hn).le.trans h
  by_cases h0 : n=0
  · exact h0.le.trans hm
  · exact (Real.sqrt_le_sqrt_iff hm).mp (le_of_mul_le_mul_left h' (Real.sqrt_pos.mpr (hn.lt_of_ne' h0)))

noncomputable def twoOp (b c : Blk) (g : Label b→Label c→ℝ) (u : Label b) (v : Label c) : ℝ :=
  labelsE b c (fun x y=>g x y*(labelKernel b u x*labelKernel c v y))

theorem twoOp_left (b c : Blk) (g : Label b→Label c→ℝ) (u : Label b) (v : Label c) :
    twoOp b c g u v=labelOp b (fun x=>labelOp c (g x) v) u := by
  unfold twoOp labelsE labelOp
  simp only [base_uniform,mul_sum]
  exact sum_congr rfl fun _ _=>sum_congr rfl fun _ _=>by ring

theorem twoOp_right (b c : Blk) (g : Label b→Label c→ℝ) (u : Label b) (v : Label c) :
    twoOp b c g u v=labelOp c (fun y=>labelOp b (fun x=>g x y) u) v := by
  unfold twoOp labelsE
  rw [base_swap]
  unfold labelOp
  simp only [base_uniform,mul_sum]
  exact sum_congr rfl fun _ _=>sum_congr rfl fun _ _=>by ring

theorem twoOp_centered (b c : Blk) (g : Label b→Label c→ℝ) :
    (∀v,base b (fun u=>twoOp b c g u v)=0) ∧ (∀u,base c (twoOp b c g u)=0) := by
  constructor
  · intro v
    simp only [twoOp_left,labelOp_zero]
  · intro u
    change base c (fun v=>twoOp b c g u v)=0
    simp only [twoOp_right,labelOp_zero]

theorem twoOp_energy (b c : Blk) (g : Label b→Label c→ℝ) :
    labelsE b c (fun u v=>twoOp b c g u v^2) ≤ labelsE b c (fun u v=>g u v^2) := by
  simp only [labelsE,twoOp_left]
  rw [base_swap b c]
  calc _ ≤ base c (fun v=>base b (fun x=>labelOp c (g x) v^2)) :=
         base_mono c fun v=>labelOp_energy b (fun x=>labelOp c (g x) v)
       _ = _ := base_swap _ _ _
       _ ≤ _ := base_mono b fun x=>labelOp_energy c (g x)

private theorem labels_flat (b c : Blk) (f : Label b→Label c→ℝ) :
    labelsE b c f=∑z : Label b×Label c,((size b)⁻¹*(size c)⁻¹)*f z.1 z.2 := by
  simp only [labelsE,base_uniform,mul_sum,Fintype.sum_prod_type,mul_assoc]

theorem twoOp_bound (b c : Blk) (f g : Label b→Label c→ℝ) :
    |labelsE b c (fun u v=>f u v*twoOp b c g u v)| ≤
      Real.sqrt (labelsE b c (fun u v=>f u v^2))*Real.sqrt (labelsE b c (fun u v=>g u v^2)) := by
  let m (z : Label b×Label c) := (size b)⁻¹*(size c)⁻¹
  have hm z : 0≤ m z := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (inv_nonneg.mpr (Nat.cast_nonneg _))
  have h := Sarkozy.DensityUpgrade.strongF_weighted_cs m hm (fun z=>f z.1 z.2) (fun z=>twoOp b c g z.1 z.2)
  change (∑z : Label b×Label c,m z*(f z.1 z.2*twoOp b c g z.1 z.2))^2≤_ at h
  have H : (labelsE b c (fun u v=>f u v*twoOp b c g u v))^2 ≤
      labelsE b c (fun u v=>f u v^2)*labelsE b c (fun u v=>twoOp b c g u v^2) := by
    simpa only [labels_flat,m] using h
  have hp : 0≤labelsE b c (fun u v=>f u v^2) := base_positive b fun u=>base_positive c fun _=>sq_nonneg _
  have hh:=Real.sqrt_le_sqrt (H.trans (mul_le_mul_of_nonneg_left (twoOp_energy b c g) hp))
  simpa only [Real.sqrt_sq_eq_abs,Real.sqrt_mul hp] using hh

end Sarkozy.RecordInduction.Selected.Repair.MatchingStar
