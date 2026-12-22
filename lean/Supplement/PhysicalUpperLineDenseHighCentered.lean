module

public import Supplement.PhysicalUpperLineDenseHighForms

/-! Exact cancellation of constants against a centered test permits all
normalizer and marginal-repair errors to be multiplied by a one-edge price. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge.High
open Sarkozy.Cuts
open Finset Sarkozy.Labellings Sarkozy.PartV Sarkozy.PartVRecords
open Sarkozy.SpectralC Sarkozy.SpectralD.StarMatrix Sarkozy.Recentering
set_option exponentiation.threshold 2048
variable {X : Type*} [Fintype X]

theorem scaled_nrm (μ : FiniteLaw X) (f a : X → ℝ) {d : ℝ} (hd : 0≤d) (h : ∀ x, |a x| ≤ d) :
    nrm μ (fun x=>a x*f x) ≤ d*nrm μ f := by
  apply le_of_sq_le_sq _ (mul_nonneg hd (nrm_nonneg ..))
  simp only [mul_pow,nrm_sq_expect,←FiniteLaw.expect_const_mul]
  exact μ.expect_mono fun x=>mul_le_mul_of_nonneg_right ((sq_abs (a x)) ▸ pow_le_pow_left₀ (abs_nonneg (a x)) (h x) 2) (sq_nonneg _)

private theorem one_form (μ : FiniteLaw X) (f g : X → ℝ) :
    form μ (fun _ _=>1) f g=μ.expect f*μ.expect g := by
  simp only [form_nested,one_mul,FiniteLaw.expect_mul_const]

private theorem drop_one (μ : FiniteLaw X) (K : X → X → ℝ) (f g : X → ℝ) (zero : μ.expect f=0 ∨ μ.expect g=0) :
    form μ (fun x y=>K x y-1) f g=form μ K f g := by
  rw [form_sub μ K (fun _ _=>1),one_form]
  rcases zero with h|h <;> simp [h]

private theorem scalar_form (μ : FiniteLaw X) (H : X → X → ℝ) (f g a b : X → ℝ) (t : ℝ) :
    form μ (fun x y=>t*(1+a x+b y)*H x y) f g =
      t*form μ H f g+t*form μ H (fun x=>a x*f x) g+t*form μ H f (fun y=>b y*g y) := by
  unfold form
  have point (x y) : f x*(t*(1+a x+b y)*H x y)*g y =
    t*(f x*H x y*g y)+t*((a x*f x)*H x y*g y)+t*(f x*H x y*(b y*g y)) := by ring
  simp only [point,FiniteLaw.expect_add,FiniteLaw.expect_const_mul]

/-- Every component with the indicated genuine potentials and normalization
is controlled on centered tests by its complete star part. -/
theorem centered_price (μ : FiniteLaw X) (H S : X → X → ℝ) (f g a b : X → ℝ) (t r : ℝ)
    (hf : μ.expect f=0) (hg : μ.expect g=0)
    (ha : ∀ x,|a x|≤1/2^78) (hb : ∀ x,|b x|≤1/2^78)
    (ht : |t-1|≤1/2^90) (hr : 0≤r ∧ r≤1/2^108)
    (whole : ∀ F G,|form μ (fun x y=>H x y-1) F G|≤2^36*r*nrm μ F*nrm μ G)
    (rem : |form μ (fun x y=>H x y-1-S x y) f g|≤2^95*r^2*nrm μ f*nrm μ g) :
    |form μ (fun x y=>t*(1+a x+b y)*H x y) f g-form μ S f g| ≤
      (1/4096)*r*nrm μ f*nrm μ g := by
  let F := fun x=>a x*f x
  let G := fun y=>b y*g y
  let M := r*nrm μ f*nrm μ g
  have m0 : 0≤M := mul_nonneg (mul_nonneg hr.1 (nrm_nonneg ..)) (nrm_nonneg ..)
  have all (u v) (h : μ.expect u=0 ∨ μ.expect v=0) : |form μ H u v|≤2^36*r*nrm μ u*nrm μ v := by
    simpa only [drop_one μ H u v h] using whole u v
  have b0 : |form μ H f g|≤2^36*M := (all f g (Or.inl hf)).trans_eq (by dsimp [M]; ring)
  have bf : |form μ H F g|≤(2^36/2^78)*M := by
    apply (all F g (Or.inr hg)).trans
    calc _ ≤ 2^36*r*((1/2^78)*nrm μ f)*nrm μ g :=
               mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (scaled_nrm μ f a (by norm_num) ha) (mul_nonneg (by norm_num) hr.1)) (nrm_nonneg ..)
         _ = _ := by dsimp [M]; ring
  have bg : |form μ H f G|≤(2^36/2^78)*M := by
    apply (all f G (Or.inl hf)).trans
    calc _ ≤ 2^36*r*nrm μ f*((1/2^78)*nrm μ g) :=
               mul_le_mul_of_nonneg_left (scaled_nrm μ g b (by norm_num) hb) (mul_nonneg (mul_nonneg (by norm_num) hr.1) (nrm_nonneg ..))
         _ = _ := by dsimp [M]; ring
  have ht2 : |t|≤2 := by have h := abs_le.mp ht; rw [abs_le]; constructor <;> linarith only [h.1,h.2]
  have h0 := mul_le_mul ht b0 (abs_nonneg _) (by norm_num)
  have h1 := mul_le_mul ht2 bf (abs_nonneg _) (by norm_num)
  have h2 := mul_le_mul ht2 bg (abs_nonneg _) (by norm_num)
  rw [←abs_mul] at h0 h1 h2
  have h3 : |form μ H f g-form μ S f g|≤(2^95/2^108)*M := by
    rw [form_sub μ (fun x y=>H x y-1) S,drop_one μ H _ _ (Or.inl hf)] at rem
    apply rem.trans
    calc _ = 2^95*(r*M) := by dsimp only [M]; ring
         _ ≤ 2^95*((1/2^108)*M) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr.2 m0) (by norm_num)
         _ = _ := by ring
  rw [scalar_form]
  change |t*form μ H f g+t*form μ H F g+t*form μ H f G-form μ S f g|≤_
  rw [show t*form μ H f g+t*form μ H F g+t*form μ H f G-form μ S f g=
      (t-1)*form μ H f g+t*form μ H F g+t*form μ H f G+(form μ H f g-form μ S f g) by ring]
  refine (abs_add_le ..).trans ((add_le_add ((abs_add_le ..).trans ((add_le_add ((abs_add_le ..).trans (add_le_add h0 h1)) h2))) h3).trans ?_)
  change _ ≤ (1/4096)*r*nrm μ f*nrm μ g
  rw [show (1/4096)*r*nrm μ f*nrm μ g=(1/4096)*M by dsimp [M]; ring]
  linarith only [m0]

end Sarkozy.RecordInduction.UpperRepair.DenseMerge.High
