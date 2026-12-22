module
public import Supplement.PhysicalUpperLineDenseLowPotentialBias
import all Supplement.PhysicalUpperLineDenseHighCentered

/-! A normalized additive correction uses the two centered-potential covariances
for its constant modes, and the centered raw form for its remaining modes. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low
open Sarkozy.Recentering Sarkozy.Cuts
variable {X : Type*} [Fintype X]

theorem centered_correction (μ : FiniteLaw X) (H S : X→X→ℝ) (f g a b : X→ℝ)
    {r t A B P Q Z T C M D : ℝ} (rr : 0≤r) (aa : 0≤A) (bb : 0≤B) (pp : 0≤P) (qq : 0≤Q)
    (zz : 0≤Z) (cc : 0≤C)
    (hf : μ.expect f=0) (hg : μ.expect g=0)
    (fa : ∀ x,|a x|≤A*r) (fb : ∀ y,|b y|≤B*r)
    (ca : |μ.expect (fun x=>a x*f x)|≤P*r*nrm μ f) (cb : |μ.expect (fun x=>b x*g x)|≤Q*r*nrm μ g)
    (ht : |t-1|≤Z*r) (ht2 : |t|≤T)
    (centered : ∀ u v, μ.expect u=0 → μ.expect v=0 → |High.form μ H u v|≤C*r*nrm μ u*nrm μ v)
    (left : |High.form μ H f (fun _=>1)|≤M*r*nrm μ f) (right : |High.form μ H (fun _=>1) g|≤M*r*nrm μ g)
    (rem : |High.form μ H f g-High.form μ S f g|≤D*r^2*nrm μ f*nrm μ g) :
    |High.form μ (fun x y=>t*(1+a x+b y)*H x y) f g-High.form μ S f g|≤
      (Z*C+T*(C*(A+B)+M*(P+Q))+D)*r^2*nrm μ f*nrm μ g := by
  let F:=fun x=>a x*f x
  let G:=fun y=>b y*g y
  have fsize:=High.scaled_nrm μ f a (mul_nonneg aa rr) fa
  have gsize:=High.scaled_nrm μ g b (mul_nonneg bb rr) fb
  have l₁: |High.form μ H (center μ F) g|≤C*r*(A*r*nrm μ f)*nrm μ g :=
    (centered _ _ (expect_center ..) hg).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((nrm_center_le ..).trans fsize) (mul_nonneg cc rr)) (nrm_nonneg ..))
  have l₂: |μ.expect F*High.form μ H (fun _=>1) g|≤(P*r*nrm μ f)*(M*r*nrm μ g) := by
    rw [abs_mul]
    exact mul_le_mul ca right (abs_nonneg _) (mul_nonneg (mul_nonneg pp rr) (nrm_nonneg ..))
  have ls : High.form μ H (center μ F) g=High.form μ H F g-μ.expect F*High.form μ H (fun _=>1) g := by
    simp only [High.form,center,sub_mul,FiniteLaw.expect_sub,one_mul,mul_assoc,FiniteLaw.expect_const_mul]
  rw [ls] at l₁
  have l:= (abs_add_le (High.form μ H F g-μ.expect F*High.form μ H (fun _=>1) g)
      (μ.expect F*High.form μ H (fun _=>1) g)).trans (add_le_add l₁ l₂)
  rw [sub_add_cancel] at l
  have r₁: |High.form μ H f (center μ G)|≤C*r*nrm μ f*(B*r*nrm μ g) :=
    (centered _ _ hf (expect_center ..)).trans (mul_le_mul_of_nonneg_left
      ((nrm_center_le ..).trans gsize) (mul_nonneg (mul_nonneg cc rr) (nrm_nonneg ..)))
  have r₂: |μ.expect G*High.form μ H f (fun _=>1)|≤(Q*r*nrm μ g)*(M*r*nrm μ f) := by
    rw [abs_mul]
    exact mul_le_mul cb left (abs_nonneg _) (mul_nonneg (mul_nonneg qq rr) (nrm_nonneg ..))
  have rs : High.form μ H f (center μ G)=High.form μ H f G-μ.expect G*High.form μ H f (fun _=>1) := by
    simp only [High.form,center,mul_sub,FiniteLaw.expect_sub,mul_one,FiniteLaw.expect_mul_const]; ring
  rw [rs] at r₁
  have rightTerm:=(abs_add_le (High.form μ H f G-μ.expect G*High.form μ H f (fun _=>1))
    (μ.expect G*High.form μ H f (fun _=>1))).trans (add_le_add r₁ r₂)
  rw [sub_add_cancel] at rightTerm
  have z:=mul_le_mul ht (centered f g hf hg) (abs_nonneg _) (mul_nonneg zz rr)
  have ls:=mul_le_mul ht2 l (abs_nonneg _) ((abs_nonneg _).trans ht2)
  have rs:=mul_le_mul ht2 rightTerm (abs_nonneg _) ((abs_nonneg _).trans ht2)
  rw [←abs_mul] at z ls rs
  rw [High.scalar_form]
  change |t*High.form μ H f g+t*High.form μ H F g+t*High.form μ H f G-High.form μ S f g|≤_
  rw [show t*High.form μ H f g+t*High.form μ H F g+t*High.form μ H f G-High.form μ S f g=
    (t-1)*High.form μ H f g+t*High.form μ H F g+t*High.form μ H f G+(High.form μ H f g-High.form μ S f g) by ring]
  exact (abs_add_le ..).trans ((add_le_add ((abs_add_le ..).trans
    (add_le_add ((abs_add_le ..).trans (add_le_add z ls)) rs)) rem).trans_eq (by ring))
end Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low
