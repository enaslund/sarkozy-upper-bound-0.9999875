module

public import Supplement.SelectedUpperRowTwinJointStars
public import Supplement.SelectedUpperRowTwinFoldRemainders

/-! Transfer the coupled star form to the strict injective law using the same
isometry for both test functions. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.Twin.Joint
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.Labellings Sarkozy.JointRows
  Sarkozy.JointRows.StarOps Sarkozy.JointRows.PaleyGauss Sarkozy.Peyre Sarkozy.ExtractionK
open LayerFold (Flat)
variable {p : ℕ} [Fact p.Prime]

theorem reference_stars (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b) :
    let η := law hp W hb
    let r := (√(p:ℝ))⁻¹
    PerpBound η (sk p false) (24*r) ∧
    ∀ f g : Flat p→ℝ, η.expect f=0 → η.expect g=0 →
     |kf η (sk p false) f f|+|kf η (sk p false) g g|+2*|kf η (sk p true) f g|≤
        23*r*(nrm η f^2+nrm η g^2) := by
  intro η r
  classical
  let ν := sites hp W hb
  let lam := blockLaw ν
  have big : (10:ℝ)^14≤p := by exact_mod_cast hp
  have p0 : (0:ℝ)<p := by linarith only [big]
  have prob : 1-1/1000000≤prob lam Function.Injective := by
    have d := Cuts.prob_injective_ge ν (κ:=4001/1000) (fun i t=>by rw [ZMod.card];exact density hp W hb i t)
    rw [show (Fintype.card (Fin 6)).choose 2=15 by decide,ZMod.card] at d
    have e : (15:ℝ)*(4001/1000)/(p:ℝ)≤1/1000000 := (div_le_iff₀ p0).mpr (by linarith only [big])
    change _ ≤ prob lam Function.Injective at d
    norm_num only [Nat.cast_ofNat] at d
    rw [←mul_div_assoc] at d
    linarith only [d,e]
  have q : 0<Peyre.prob lam Function.Injective := (by norm_num : (0:ℝ)<1-1/1000000).trans_le prob
  have eq : law hp W hb=Peyre.condLaw lam Function.Injective q := by
    apply FiniteLaw.ext
    intro x
    rw [show (Peyre.condLaw lam Function.Injective q).weight x=_ from Coll.strict_product_weight (A b) (positive hp W hb) q x]
    change (if x∈S b then ((S b).card:ℝ)⁻¹ else 0)=_
    rw [show S b=Coll.strictSet (A b) from strict ..]

  let P := Peyre.prob lam Function.Injective
  let U := Cuts.iota lam Function.Injective
  have hm (f : Flat p→ℝ) (hf : η.expect f=0) : lam.expect (U f)=0 := by
    change lam.expect (Cuts.iota lam Function.Injective f)=0
    rw [Cuts.expect_iota lam Function.Injective q,←eq,hf,mul_zero]
  have hN (f : Flat p→ℝ) : nrm lam (U f)=nrm η f := by
    change _=nrm (law hp W hb) f
    rw [eq]; exact Cuts.nrm_iota lam Function.Injective q f
  have hk (s : Bool) (f g : Flat p→ℝ) : kf η (sk p s) f g=kf lam (sk p s) (U f) (U g)/P := by
    change kf (law hp W hb) _ _ _=_
    rw [eq,Restrict.kf_eq_kernelForm,Cuts.kernelForm_cond,Real.sqrt_mul_self q.le,←Restrict.kf_eq_kernelForm]
  have hr : 0≤r := by positivity
  obtain ⟨op,joint⟩ := product_stars hp h3 W hb
  constructor
  · intro f g hf hg
    have h := op (U f) (U g) (hm f hf) (hm g hg)
    change _≤23*r*nrm lam (U f)*nrm lam (U g) at h
    rw [hN,hN] at h
    rw [hk,abs_div,abs_of_pos q,div_le_iff₀ q]
    apply h.trans
    have hyp : (23:ℝ)≤24*P := by dsimp only [P];linarith only [prob]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hyp hr)
      (FiveType.nrm_nonneg η f)) (FiveType.nrm_nonneg η g)).trans_eq (by ring)
  · intro f g hf hg
    have h := joint (U f) (U g) (hm f hf) (hm g hg)
    change _ ≤(2295/100)*r*(nrm lam (U f)^2+nrm lam (U g)^2) at h
    rw [hN,hN] at h
    rw [hk,hk,hk,abs_div,abs_div,abs_div,abs_of_pos q,←add_div,←mul_div_assoc,←add_div,div_le_iff₀ q]
    apply h.trans
    have hyp : (2295/100:ℝ)≤23*P := by dsimp only [P];linarith only [prob]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hyp hr)
      (add_nonneg (sq_nonneg _) (sq_nonneg _))).trans_eq (by ring)

end Sarkozy.RecordInduction.UpperPrime.JointRows.Twin.Joint
