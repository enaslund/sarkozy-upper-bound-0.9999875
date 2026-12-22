module
public import Supplement.PhysicalUpperLineDenseLowArmPrices
import all Supplement.PhysicalUpperLineDenseHighCentered

/-! The complete star bound and the physical remainder control either
one-sided raw expectation without the pointwise insertion loss. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low
open Sarkozy.Recentering Sarkozy.Cuts
variable {X : Type*} [Fintype X]

private theorem bound {x y a b : ℝ} (d : |x-y|≤b) (s : |y|≤a) : |x|≤a+b := by
  simpa only [sub_add_cancel,add_comm b a] using (abs_add_le (x-y) y).trans (add_le_add d s)

theorem raw_one (μ : FiniteLaw X) (H S : X→X→ℝ) (F : X→ℝ)
    (hF : μ.expect F=0) (rev : Bool) {a b : ℝ}
    (rem : ∀ f g, |High.form μ (fun x y=>H x y-1-S x y) f g| ≤ b*nrm μ f*nrm μ g)
    (stars : |if rev then High.form μ S (fun _=>1) F else High.form μ S F (fun _=>1)|≤a*nrm μ F) :
    |if rev then High.form μ H (fun _=>1) F else High.form μ H F (fun _=>1)|≤(a+b)*nrm μ F := by
  have move (f g) (hf : μ.expect f=0 ∨ μ.expect g=0) :
      |High.form μ H f g-High.form μ S f g|≤b*nrm μ f*nrm μ g := by
    have h:=rem f g
    rw [High.form_sub μ (fun x y=>H x y-1) S,High.drop_one μ H f g hf] at h
    exact h
  cases rev
  · simp only [Bool.false_eq_true,ite_false] at stars ⊢
    have d:=move F (fun _=>1) (Or.inl hF)
    rw [Cuts.nrm_one,mul_one] at d
    exact (bound d stars).trans_eq (by ring)
  · simp only [ite_true] at stars ⊢
    have d:=move (fun _=>1) F (Or.inr hF)
    rw [Cuts.nrm_one,mul_one] at d
    exact (bound d stars).trans_eq (by ring)

end Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low
