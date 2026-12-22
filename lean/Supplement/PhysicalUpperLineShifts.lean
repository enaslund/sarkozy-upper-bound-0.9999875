module

public import Supplement.PhysicalUpperLineConstant
public import Sarkozy.Labellings.Extension

/-! Count translations which satisfy at most six simultaneous strict square
queries. Repeated differences prescribe the same sign and are counted once. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.TranslationRepair
open Finset Sarkozy.Labellings

variable {p : ℕ} [Fact p.Prime]

def accepts (d : Chamber→ZMod p) (c : ZMod p) := ∀ j,quadraticChar (ZMod p) (c-d j)=1

noncomputable def good (d : Chamber→ZMod p) : Finset (ZMod p) := by
  classical exact univ.filter (accepts d)

/-- A lower bound uniform also in the collision pattern of the six differences. -/
theorem many (hp : 2^47≤p) (w : WeilBound (ZMod p)) (d : Chamber→ZMod p) :
    (p:ℝ)*(99/100)≤64*((good d).card:ℝ) := by
  classical
  let R := univ.image d
  have hR : R.card≤6 := (card_image_le.trans (by decide : (univ:Finset Chamber).card≤6))
  have e : good d=admissible (fun u : R => u.val) (fun _ => 1) R := by
    ext c
    simp only [good,admissible,mem_filter,mem_univ,true_and,accepts]
    constructor
    · intro h
      refine ⟨?_,?_⟩
      · intro hc
        obtain ⟨j,_,hj⟩ := mem_image.mp hc
        have hh := h j
        simp [hj] at hh
      · rintro ⟨u,hu⟩
        obtain ⟨j,_,rfl⟩ := mem_image.mp hu
        exact h j
    · intro h j
      exact h.2 ⟨d j,mem_image.mpr ⟨j,mem_univ _,rfl⟩⟩
  have h := (extension_bounds w (fun u : R=>u.val) Subtype.val_injective (fun _=>1)
    (fun _=>Or.inl rfl) R Subtype.prop).2
  rw [ZMod.card,Fintype.card_coe,←e] at h
  have hA : gradedA R.card≤98 := by
    generalize R.card=n at hR ⊢
    interval_cases n <;> norm_num [gradedA]
  have hB : gradedB R.card≤31 := by
    generalize R.card=n at hR ⊢
    interval_cases n <;> norm_num [gradedB]
  have hpow : (2:ℝ)^R.card≤64 := (pow_le_pow_right₀ (by norm_num) hR).trans_eq (by norm_num)
  have hr : (R.card:ℝ)≤6 := by exact_mod_cast hR
  have hs : (1000000:ℝ) ≤ √(p:ℝ) := (Real.le_sqrt (by norm_num) (Nat.cast_nonneg p)).mpr
    (by exact_mod_cast (show 1000000^2≤p by omega))
  have h2 := Real.sq_sqrt (Nat.cast_nonneg p)
  have hprod := mul_le_mul_of_nonneg_right hA (Real.sqrt_nonneg (p:ℝ))
  have hcost := mul_le_mul hpow hr (Nat.cast_nonneg _) (by norm_num)
  have hval := mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg (good d).card : (0:ℝ)≤_)
  nlinarith only [h,hprod,hcost,hB,hval,h2,hs,mul_nonneg (sub_nonneg.mpr hs) (Real.sqrt_nonneg (p:ℝ))]

end Sarkozy.RecordInduction.UpperRepair.TranslationRepair
