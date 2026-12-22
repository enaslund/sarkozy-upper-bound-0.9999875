module

public import Supplement.PhysicalUpperLineMatchingPermutation

/-! The CL target rotation has two three-cycles. Its antisymmetric
difference has norm at most √3, giving the leading √3/2 in the
symmetrized six-edge comparison. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.ConstantLine
open Finset Matrix Sarkozy.NormBoundsPaper Sarkozy.Recentering Sarkozy.SpectralC Sarkozy.IndexSupport
open Nine.Strict (matrixOf)
variable {p : ℕ} [Fact p.Prime]

private theorem rotMean (f : Y p→ℝ) : (u6 p).expect (fun x=>f (rotTuple p x))=(u6 p).expect f := by
  simp only [u6,FiniteLaw.expect_uniform]
  rw [Equiv.sum_comp (rotTuple p) f]

private theorem rotNorm (f : Y p→ℝ) : nrm (u6 p) (fun x=>f (rotTuple p x))=nrm (u6 p) f :=
  congrArg Real.sqrt (rotMean (fun x=>f x*f x))

private theorem norm_dif (f : Y p→ℝ) :
    nrm (u6 p) (fun x=>f (rotTuple p x)-f (rotTuple p (rotTuple p x)))≤√3*nrm (u6 p) f := by
  let T := rotTuple p
  let v := fun x=>f (T x)-f (T (T x))
  have h3 (x) : T (T (T x))=x := rot_three x
  have pos := (u6 p).expect_nonneg (fun x=>sq_nonneg (f x+f (T x)+f (T (T x))))
  have iden : (u6 p).expect (fun x=>(f x+f (T x)+f (T (T x)))^2) =
      9*(u6 p).expect (fun x=>(f x)^2)-3*(u6 p).expect (fun x=>(v x)^2) := by
    have eq (x) : (f x+f (T x)+f (T (T x)))^2 =
        (3*(f x)^2+3*(f (T x))^2+3*(f (T (T x)))^2)-(v x)^2-(v (T x))^2-(v (T (T x)))^2 := by
      dsimp only [v]
      simp only [h3]
      ring
    simp only [eq,FiniteLaw.expect_sub,FiniteLaw.expect_add,FiniteLaw.expect_const_mul]
    have e (g : Y p→ℝ) : (u6 p).expect (fun x=>g (T x))=(u6 p).expect g := rotMean g
    rw [e (fun x=>f (T x)^2),e (fun x=>f x^2),e (fun x=>v (T x)^2),e (fun x=>v x^2)]
    ring
  have nf := Cuts.nrm_sq_expect (u6 p) f
  have nv := Cuts.nrm_sq_expect (u6 p) v
  change nrm (u6 p) v≤_
  exact le_of_sq_le_sq (by rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤3)];linarith) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

private theorem simultaneous (h3 : p%4=3) (f g : Y p→ℝ) :
    tensorForm h3 (fun x=>f (rotTuple p x)) (fun x=>g (rotTuple p x))=tensorForm h3 f g := by
  let T := rotTuple p
  let M := piKron (fun _ : ZMod 6=>matrixOf (paleyPair h3))
  have invM (x y : Y p) : M (T x) (T y)=M x y :=
    rot.symm.prod_comp (fun j=>matrixOf (paleyPair h3) (x j) (y j))
  change (∑ x,f (T x)*(∑ y,M x y*g (T y)))=∑ x,f x*(∑ y,M x y*g y)
  rw [←Equiv.sum_comp T (fun x=>f x*(∑ y,M x y*g y))]
  apply sum_congr rfl
  intro x _
  congr 1
  rw [←Equiv.sum_comp T (fun y=>M (T x) y*g y)]
  simp only [invM]

private theorem linear_sub (h3 : p%4=3) (f g v : Y p→ℝ) :
    tensorForm h3 f (fun x=>g x-v x)=tensorForm h3 f g-tensorForm h3 f v := by
  unfold tensorForm mulVec dotProduct
  simp only [mul_sub,sum_sub_distrib]

/-- Raw matched pair form after the actual permutation of the six target sites. -/
noncomputable def rotated (h3 : p%4=3) (f g : Y p→ℝ) := tensorForm h3 f (fun x=>g (rotTuple p x))

theorem rotated_ordered (hp : 2^47≤p) (h3 : p%4=3) (f g : Y p→ℝ) :
    |rotated h3 f g-(u6 p).expect f*(u6 p).expect g|≤rho p*nrm (u6 p) f*nrm (u6 p) g := by
  simpa only [rotated,rotMean,rotNorm] using tensor_bound hp h3 f (fun x=>g (rotTuple p x))

theorem rotated_symmetric (hp : 2^47≤p) (h3 : p%4=3) (f g : Y p→ℝ) :
    |(rotated h3 f g+rotated h3 g f)/2-(u6 p).expect f*(u6 p).expect g|≤
      (√3/2*rho p+2*rp p^2)*nrm (u6 p) f*nrm (u6 p) g := by
  let T := rotTuple p
  let g₁ := fun x=>g (T x)
  let g₂ := fun x=>g (T (T x))
  have E1 : (u6 p).expect g₁=(u6 p).expect g := rotMean g
  have E2 : (u6 p).expect g₂=(u6 p).expect g := (rotMean g₁).trans E1
  have N2 : nrm (u6 p) g₂=nrm (u6 p) g := (rotNorm g₁).trans (rotNorm g)
  have swap : rotated h3 g f=tensorForm h3 g₂ f := by
    have e : (fun x=>g₂ (rotTuple p x))=g := funext fun x=>congrArg g (rot_three x)
    simpa only [rotated,e] using simultaneous h3 g₂ f
  have A := tensor_bound hp h3 f (fun x=>g₁ x-g₂ x)
  rw [FiniteLaw.expect_sub,E1,E2,sub_self,mul_zero,sub_zero] at A
  have B := tensor_sym hp h3 f g₂
  rw [E2,N2] at B
  have D := norm_dif g
  have R := (radii hp).1
  have h := add_le_add (mul_le_mul_of_nonneg_left (A.trans
    (mul_le_mul_of_nonneg_left D (mul_nonneg R (Real.sqrt_nonneg _)))) (by norm_num : (0:ℝ)≤1/2)) B
  rw [swap]
  change |(tensorForm h3 f g₁+tensorForm h3 g₂ f)/2-_|≤_
  calc _ = |(1/2)*(tensorForm h3 f g₁-tensorForm h3 f g₂)+
              ((tensorForm h3 f g₂+tensorForm h3 g₂ f)/2-(u6 p).expect f*(u6 p).expect g)| := by ring_nf
       _ ≤ _ := (abs_add_le ..).trans (by
         rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤1/2),←linear_sub]
         exact h.trans_eq (by ring))

end Sarkozy.RecordInduction.UpperRepair.ConstantLine
