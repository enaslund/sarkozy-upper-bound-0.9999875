module

public import Supplement.PhysicalUpperLineDenseLowRelative
public import Supplement.PhysicalUpperLineDenseLowRLStars

/-! A centered estimate extends to a test with just one centered side by
charging the corresponding real physical row. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low
open Finset Sarkozy.SpectralD Sarkozy.Labellings Sarkozy.Cuts Sarkozy.PartV Sarkozy.Recentering
variable {X : Type*} [Fintype X]

private theorem row_nrm (μ : FiniteLaw X) (v : X→ℝ) {d : ℝ} (d0 : 0≤d)
    (h : ∀ x, μ.weight x≠0 → |v x|≤d) : nrm μ v≤d := by
  apply le_of_sq_le_sq _ d0
  rw [nrm_sq_expect,←μ.expect_const (d^2)]
  unfold FiniteLaw.expect
  exact sum_le_sum fun x _=>by
    by_cases sm : μ.weight x=0
    · simp [sm]
    have b:=pow_le_pow_left₀ (abs_nonneg _) (h x sm) 2
    rw [sq_abs] at b
    exact mul_le_mul_of_nonneg_left b (μ.nonneg _)

private theorem row_form (μ : FiniteLaw X) (H : X→X→ℝ) (F : X→ℝ) (hF : μ.expect F=0)
    (flip : Bool) :
    (if flip then High.form μ H (fun _=>1) F else High.form μ H F (fun _=>1))=
    ip μ (fun x=>μ.expect (fun y=>if flip then H y x else H x y)-1) F := by
  cases flip
  · simp only [Bool.false_eq_true,ite_false,High.form_nested,one_mul,mul_one,ip,sub_mul,FiniteLaw.expect_sub,hF,sub_zero]
    exact μ.expect_congr fun x=>mul_comm .. 
  · simp only [ite_true,High.form,one_mul,ip,sub_mul,FiniteLaw.expect_sub,hF,sub_zero]
    rw [Cuts.expect_comm μ μ]
    exact μ.expect_congr fun x=>μ.expect_mul_const _ _

theorem centered_from_star (μ : FiniteLaw X) (H S : X→X→ℝ) (f g : X→ℝ) (hf : μ.expect f=0)
    {a b : ℝ} (star : |High.form μ S f g|≤a*nrm μ f*nrm μ g)
    (rem : |High.form μ (fun x y=>H x y-1-S x y) f g|≤b*nrm μ f*nrm μ g) :
    |High.form μ H f g|≤(a+b)*nrm μ f*nrm μ g := by
  have id : High.form μ (fun x y=>H x y-1) f g=High.form μ H f g := by
    rw [High.form_sub]
    simp only [High.form_nested,one_mul,FiniteLaw.expect_mul_const,hf,zero_mul,sub_zero]
  rw [High.form_sub μ (fun x y=>H x y-1) S,id] at rem
  have h:=(abs_add_le (High.form μ H f g-High.form μ S f g) (High.form μ S f g)).trans (add_le_add rem star)
  rw [sub_add_cancel] at h
  exact h.trans_eq (by ring)

theorem mixed_of_forms (μ : FiniteLaw X) (H : X→X→ℝ) (f g : X→ℝ) {a b : ℝ} (a0 : 0≤a)
    (centered : ∀ F G, μ.expect F=0 → μ.expect G=0 → |High.form μ H F G|≤a*nrm μ F*nrm μ G)
    (one : ∀ (F : X→ℝ), μ.expect F=0 → ∀ flip : Bool,
      |if flip then High.form μ H (fun _=>1) F else High.form μ H F (fun _=>1)|≤b*nrm μ F)
    (zero : μ.expect f=0 ∨ μ.expect g=0) :
    |High.form μ H f g|≤(a+b)*nrm μ f*nrm μ g := by
  rcases zero with hf|hg
  · have c:=centered f (center μ g) hf (expect_center ..)
    have k:=(c.trans (mul_le_mul_of_nonneg_left (nrm_center_le ..) (mul_nonneg a0 (nrm_nonneg ..))))
    have q:=mul_le_mul (abs_expect_le_nrm μ g) (one f hf false) (abs_nonneg _) (nrm_nonneg ..)
    have split : High.form μ H f (center μ g)=High.form μ H f g-μ.expect g*High.form μ H f (fun _=>1) := by
      simp only [High.form,center,mul_sub,FiniteLaw.expect_sub,mul_one,mul_comm (μ.expect g),←FiniteLaw.expect_mul_const]
    rw [split] at k
    have h:=(abs_add_le (High.form μ H f g-μ.expect g*High.form μ H f (fun _=>1)) (μ.expect g*High.form μ H f (fun _=>1))).trans
      (add_le_add k ((abs_mul ..).le.trans q))
    rw [sub_add_cancel] at h
    exact h.trans_eq (by ring)
  · have c:=centered (center μ f) g (expect_center ..) hg
    have k:=c.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (nrm_center_le ..) a0) (nrm_nonneg ..))
    have q:=mul_le_mul (abs_expect_le_nrm μ f) (one g hg true) (abs_nonneg _) (nrm_nonneg ..)
    have split : High.form μ H (center μ f) g=High.form μ H f g-μ.expect f*High.form μ H (fun _=>1) g := by
      simp only [High.form,center,sub_mul,FiniteLaw.expect_sub,one_mul,mul_assoc,FiniteLaw.expect_const_mul]
    rw [split] at k
    have h:=(abs_add_le (High.form μ H f g-μ.expect f*High.form μ H (fun _=>1) g) (μ.expect f*High.form μ H (fun _=>1) g)).trans
      (add_le_add k ((abs_mul ..).le.trans q))
    rw [sub_add_cancel] at h
    exact h.trans_eq (by ring)

theorem mixed (μ : FiniteLaw X) (H : X→X→ℝ) (f g : X→ℝ) {a b : ℝ} (a0 : 0≤a) (b0 : 0≤b)
    (centered : ∀ F G, μ.expect F=0 → μ.expect G=0 → |High.form μ H F G|≤a*nrm μ F*nrm μ G)
    (row : ∀ flip : Bool, ∀ x, μ.weight x≠0 → |μ.expect (fun y=>if flip then H y x else H x y)-1|≤b)
    (zero : μ.expect f=0 ∨ μ.expect g=0) :
    |High.form μ H f g|≤(a+b)*nrm μ f*nrm μ g := by
  have one (F : X→ℝ) (hF : μ.expect F=0) (flip : Bool) :
      |if flip then High.form μ H (fun _=>1) F else High.form μ H F (fun _=>1)|≤b*nrm μ F := by
    rw [row_form μ H F hF flip]
    exact (abs_ip_le ..).trans (mul_le_mul_of_nonneg_right (row_nrm μ _ b0 (row flip)) (nrm_nonneg ..))
  exact mixed_of_forms μ H f g a0 centered one zero

end Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low
