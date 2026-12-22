module

public import Supplement.SelectedUpperRowPathStars
public import Supplement.SelectedUpperRowPathCoordinates
public import Supplement.SelectedUpperRowPathReference

/-! Both compressed stars at the genuine injective pinned law. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.ReservedFold.Path
open Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.JointRows Sarkozy.Peyre Sarkozy.Labellings
variable {p : ℕ} [Fact p.Prime]

theorem reference_stars (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b : Y p) :
    let η := ref hp h3 W b
    let r := (√(p:ℝ))⁻¹
    (∀ s, PerpBound η (sk p s) ((if s then 401/100 else 5:ℝ)*r)) ∧
    ∀ f g : Y p→ℝ, η.expect f=0 → η.expect g=0 →
      |kf η (sk p false) f f|+|kf η (sk p false) g g|+2*|kf η (sk p true) f g| ≤
        (482/100)*r*(nrm η f^2+nrm η g^2) := by
  intro η r
  let m := iid hp h3 W b
  let I := fun x=>x∈support b
  let P := prob m I
  let U := Cuts.iota m I
  have hP : 0<P := reference_pos hp h3 W b
  have hbig : (10:ℝ)^14≤p := by exact_mod_cast hp
  have hlo : 999/1000≤P := by
    apply le_trans ?_ (reference_mass hp h3 W b)
    have : 15/(p:ℝ)≤1/1000 := by rw [div_le_iff₀ (by linarith : (0:ℝ)<p)]; linarith
    linarith
  have hr : 0≤r := by dsimp only [r]; positivity
  have eq : η=condLaw m I hP := reference_cond hp h3 W b
  have hm (f : Y p→ℝ) (hf : η.expect f=0) : m.expect (U f)=0 := by
    change m.expect (Cuts.iota m I f)=0
    rw [Cuts.expect_iota m I hP,←eq,hf,mul_zero]
  have hN (f : Y p→ℝ) : nrm m (U f)=nrm η f := by
    rw [eq]; exact Cuts.nrm_iota m I hP f
  have hk (s : Bool) (f g : Y p→ℝ) : kf η (sk p s) f g=kf m (sk p s) (U f) (U g)/P := by
    rw [eq,Restrict.kf_eq_kernelForm,Cuts.kernelForm_cond,Real.sqrt_mul_self hP.le,←Restrict.kf_eq_kernelForm]
  obtain ⟨op,joint⟩ := product_stars hp h3 (coord hp h3 W b) (coordinate_density hp h3 W b)
    (coordinate_mean hp h3 W b)
  constructor
  · intro s f g hf hg
    have h := op s (U f) (U g) (hm f hf) (hm g hg)
    change |kf m (sk p s) (U f) (U g)| ≤ (((if s then 4 else 24/5:ℝ)+1/1000)*r)*nrm m (U f)*nrm m (U g) at h
    rw [hN,hN] at h
    rw [hk,abs_div,abs_of_pos hP,div_le_iff₀ hP]
    apply h.trans
    have hyp : ((if s then 4 else 24/5:ℝ)+1/1000)≤(if s then 401/100 else 5:ℝ)*P := by
      cases s <;> norm_num <;> linarith
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hyp hr)
      (FiveType.nrm_nonneg η f)) (FiveType.nrm_nonneg η g)).trans_eq (by ring)
  · intro f g hf hg
    have h := joint (U f) (U g) (hm f hf) (hm g hg)
    change _ ≤ (481/100)*r*(nrm m (U f)^2+nrm m (U g)^2) at h
    rw [hN,hN] at h
    rw [hk,hk,hk,abs_div,abs_div,abs_div,abs_of_pos hP,←add_div,←mul_div_assoc,←add_div,div_le_iff₀ hP]
    apply h.trans
    have hyp : (481/100:ℝ)≤(482/100)*P := by linarith
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hyp hr)
      (add_nonneg (sq_nonneg _) (sq_nonneg _))).trans_eq (by ring)

theorem coarse_star (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b : Y p) (s : Bool) :
    PerpBound (ref hp h3 W b) (sk p s) (10*(√(p:ℝ))⁻¹) := by
  intro f g hf hg
  apply ((reference_stars hp h3 W b).1 s f g hf hg).trans
  apply mul_le_mul_of_nonneg_right _ (FiveType.nrm_nonneg _ _)
  apply mul_le_mul_of_nonneg_right _ (FiveType.nrm_nonneg _ _)
  apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (Real.sqrt_nonneg _))
  cases s <;> norm_num

end Sarkozy.RecordInduction.UpperPrime.JointRows.ReservedFold.Path
