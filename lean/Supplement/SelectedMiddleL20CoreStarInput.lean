module

public import Sarkozy.Cuts.NormSums

/-! The constant, one-coordinate, and two-coordinate pieces of a test
function on the two independent private labels in a core-pin slice. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Protected.CorePin.Input
open Sarkozy.Cuts Sarkozy.Recentering

variable {X : Type*} [Fintype X] (μ : FiniteLaw X) (f : X×X→ℝ)

noncomputable def avg := (μ.product μ).expect f
noncomputable def row (x : X) := μ.expect (fun y => f (x,y))
noncomputable def col (y : X) := μ.expect (fun x => f (x,y))
noncomputable def left (x : X) := row μ f x-avg μ f
noncomputable def right (y : X) := col μ f y-avg μ f
noncomputable def high (z : X×X) := f z-left μ f z.1-right μ f z.2-avg μ f

theorem row_avg : μ.expect (row μ f)=avg μ f := (FiniteLaw.expect_product _ _ _).symm
theorem col_avg : μ.expect (col μ f)=avg μ f := by rw [←row_avg]; exact Cuts.expect_comm μ μ (fun y x => f (x,y))

theorem left_avg : μ.expect (left μ f)=0 := by
  unfold left; rw [FiniteLaw.expect_sub,FiniteLaw.expect_const,row_avg,sub_self]
theorem right_avg : μ.expect (right μ f)=0 := by
  unfold right; rw [FiniteLaw.expect_sub,FiniteLaw.expect_const,col_avg,sub_self]

theorem high_row (x : X) : μ.expect (fun y => high μ f (x,y))=0 := by
  unfold high
  simp only [FiniteLaw.expect_sub,FiniteLaw.expect_const,right_avg,sub_zero]
  change row μ f x-left μ f x-avg μ f=0
  unfold left; ring

theorem high_col (y : X) : μ.expect (fun x => high μ f (x,y))=0 := by
  unfold high
  simp only [FiniteLaw.expect_sub,FiniteLaw.expect_const,left_avg,sub_zero]
  change col μ f y-right μ f y-avg μ f=0
  unfold right; ring

theorem sums (z : X×X) : f z=avg μ f+left μ f z.1+right μ f z.2+high μ f z := by unfold high; ring

/-- Orthogonal decomposition on the private input square. -/
theorem energy : nrm (μ.product μ) f^2=(avg μ f)^2+nrm μ (left μ f)^2+nrm μ (right μ f)^2+nrm (μ.product μ) (high μ f)^2 := by
  let ν := μ.product μ
  let a := left μ f
  let b := right μ f
  let d := high μ f
  let c := avg μ f
  have hx (A : X→ℝ) : ν.expect (fun z => A z.1)=μ.expect A := by rw [FiniteLaw.expect_product]; simp only [FiniteLaw.expect_const]
  have hy (B : X→ℝ) : ν.expect (fun z => B z.2)=μ.expect B := by rw [FiniteLaw.expect_product]; exact μ.expect_const (μ.expect B)
  have dx (A : X→ℝ) : ν.expect (fun z => A z.1*d z)=0 := by
    rw [FiniteLaw.expect_product]; simp only [FiniteLaw.expect_const_mul,d,high_row,mul_zero,FiniteLaw.expect_const]
  have dy (B : X→ℝ) : ν.expect (fun z => B z.2*d z)=0 := by
    rw [FiniteLaw.expect_product,Cuts.expect_comm]; simp only [FiniteLaw.expect_const_mul,d,high_col,mul_zero,FiniteLaw.expect_const]
  have ab : ν.expect (fun z => a z.1*b z.2)=0 := by
    rw [FiniteLaw.expect_product_mul,right_avg,mul_zero]
  have d0 : ν.expect d=0 := by rw [FiniteLaw.expect_product]; simp only [d,high_row,FiniteLaw.expect_const]
  have expansion (z : X×X) : f z^2=c^2+a z.1^2+b z.2^2+d z^2+
      2*c*(a z.1+b z.2+d z)+2*(a z.1*b z.2+a z.1*d z+b z.2*d z) := by
    rw [sums μ f z]; change (c+a z.1+b z.2+d z)^2=_; ring
  simp only [nrm_sq_expect]
  change ν.expect (fun z => f z^2)=c^2+μ.expect (fun x => a x^2)+μ.expect (fun x => b x^2)+ν.expect (fun z => d z^2)
  rw [ν.expect_congr expansion]
  simp only [FiniteLaw.expect_add,FiniteLaw.expect_const,FiniteLaw.expect_const_mul,dx,dy,ab,d0,hx,hy,
    a,b,left_avg,right_avg,add_zero,mul_zero]
  rw [hx (fun x => left μ f x^2),hy (fun x => right μ f x^2)]

/-- Both pure one-coordinate pieces feed the same single-character transform. -/
theorem merged_energy : nrm μ (fun x => left μ f x+right μ f x)^2 ≤
    2*(nrm μ (left μ f)^2+nrm μ (right μ f)^2) := by
  simp only [nrm_sq_expect,←FiniteLaw.expect_add,←FiniteLaw.expect_const_mul]
  apply μ.expect_mono; intro x
  nlinarith only [sq_nonneg (left μ f x-right μ f x)]

theorem merged_mean : μ.expect (fun x => left μ f x+right μ f x)=0 := by
  rw [FiniteLaw.expect_add,left_avg,right_avg,add_zero]

theorem shifted_energy (h : X→ℝ) (hz : μ.expect h=0) (c : ℝ) :
    nrm μ (fun x => h x+c)^2=nrm μ h^2+c^2 := by
  have e (x : X) : (h x+c)^2=h x^2+(2*c)*h x+c^2 := by ring
  simp only [nrm_sq_expect,e,FiniteLaw.expect_add,FiniteLaw.expect_const_mul,FiniteLaw.expect_const,hz,mul_zero,add_zero]

end Sarkozy.RecordInduction.MiddleRoot.L20.Protected.CorePin.Input
