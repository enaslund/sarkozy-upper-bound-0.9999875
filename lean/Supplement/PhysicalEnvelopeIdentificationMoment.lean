module

public import Supplement.PhysicalEnvelopeIdentificationClique

/-! Sharp digit-scale cost for a spectator drawn from the physical
reflection-closed exception. Each of its twelve constituent pair-equality
measures is an unconditional single-pair copy of the iid prefix. -/

@[expose] public section

namespace Sarkozy.RecordInduction.ClosedClique
open Finset Sarkozy.CliqueDeletion Sarkozy.DensityMoments Sarkozy.PartV Sarkozy.PartVLaws
open Sarkozy.MainAnchor

variable (p : ℕ) [Fact p.Prime] (ℓ : ℕ)
local notation "X" => ZMod (p^(2*ℓ))
local notation "Q" => MainAnchor.paperQueries
local notation "μ" => cliqueIidLaw p ℓ

private theorem six_nonnegative_tests (hp2 : p ≠ 2) (h16 : 2^16 ≤ p) (h512 : p < 2^512)
    (f : Slot → X → ℝ) (hf : ∀ v t, 0 ≤ f v t) :
    (μ).expect (fun z => if QueryEq z then ∏ v, f v (z v) else 0) ≤
      (6 / (2:ℝ)^ℓ) * ∏ v, (FiniteLaw.uniform X).lpNorm (1200/17) (f v) := by
  rw [← deletedWeight_eq_ite]
  have h := sum_le_sum (s:=univ) (fun z _ => mul_le_mul_of_nonneg_right (deletedWeight_le_sum p ℓ z)
    (prod_nonneg (s:=univ) fun v _ => hf v (z v)))
  refine h.trans ?_
  simp_rw [sum_mul]
  rw [sum_comm]
  have hbound j := (le_abs_self _).trans (queryEqMeasure_moment p ℓ hp2 h16 h512 j f)
  calc (∑ j, ∑ z, queryEqWeight p ℓ j z * ∏ v, f v (z v)) ≤ ∑ _j : Chamber, (1/(2:ℝ)^ℓ) *
        ∏ v, (FiniteLaw.uniform X).lpNorm (1200/17) (f v) := sum_le_sum fun j _ => hbound j
    _ = _ := by rw [sum_const,card_univ,DensityMoments.card_chamber,nsmul_eq_mul]; push_cast; ring

theorem refl_six_nonnegative_tests (hp2 : p ≠ 2) (h16 : 2^16 ≤ p) (h512 : p < 2^512)
    (f : Slot → X → ℝ) (hf : ∀ v t, 0 ≤ f v t) :
    (μ).expect (fun z => if QueryEq (z ∘ reservedCut.flip) then ∏ v, f v (z v) else 0) ≤
      (6 / (2:ℝ)^ℓ) * ∏ v, (FiniteLaw.uniform X).lpNorm (1200/17) (f v) := by
  let flip := reservedCut.flip
  have h := six_nonnegative_tests p ℓ hp2 h16 h512 (fun v => f (flip v)) (fun v => hf (flip v))
  rw [flip.prod_comp (fun v => (FiniteLaw.uniform X).lpNorm (1200/17) (f v))] at h
  refine le_trans (le_of_eq ?_) h
  rw [← cliqueIidLaw_perm_inv p ℓ flip (fun z => if QueryEq z then ∏ v, f (flip v) (z v) else 0)]
  apply FiniteLaw.expect_congr
  intro z
  change (if QueryEq (z ∘ flip) then ∏ v, f v (z v) else 0) =
    if QueryEq (z ∘ flip) then ∏ v, f (flip v) (z (flip v)) else 0
  rw [flip.prod_comp (fun v => f v (z v))]

/-- The actual large-prime deleted subprobability satisfies the same
published total price of twelve single-pair copies, now at the mixed-moment
exponent of the density-induction spectator argument. -/
theorem closed_spectator (hp2 : p ≠ 2) (h16 : 2^16 ≤ p) (h512 : p < 2^512) (f : Slot → X → ℝ) :
    |∑ z, restrictW μ (symQueryEq Q) z * ∏ v, f v (z v)| ≤
      (12 / (2:ℝ)^ℓ) * ∏ v, (FiniteLaw.uniform X).lpNorm (1200/17) (f v) := by
  let g := fun v x => |f v x|
  have hg v x : 0 ≤ g v x := abs_nonneg _
  have ht (z : Slot → X) : 0 ≤ ∏ v, g v (z v) := prod_nonneg fun v _ => hg v _
  have hle (z : Slot → X) : (if symQueryEq Q z then ∏ v, g v (z v) else 0) ≤
      (if QueryEq z then ∏ v, g v (z v) else 0) +
      (if QueryEq (z ∘ reservedCut.flip) then ∏ v, g v (z v) else 0) := by
    have he : symQueryEq Q z ↔ QueryEq z ∨ QueryEq (z ∘ reservedCut.flip) := by
      simp only [symQueryEq,QueryEq,Function.comp_apply,paperQueries_source_eq,paperQueries_target_eq,exists_or]
    simp only [he]
    by_cases ha : QueryEq z <;> by_cases hb : QueryEq (z ∘ reservedCut.flip) <;> simp [ha,hb,ht z]
  have hh := (μ).expect_mono hle
  rw [FiniteLaw.expect_add] at hh
  have h := hh.trans (add_le_add (six_nonnegative_tests p ℓ hp2 h16 h512 g hg)
    (refl_six_nonnegative_tests p ℓ hp2 h16 h512 g hg))
  rw [sum_restrictW_mul]
  refine ((μ).abs_expect_le _).trans ?_
  have hprod (z : Slot → X) : |∏ v, f v (z v)| = ∏ v, g v (z v) := Finset.abs_prod _ _
  have hav (z : Slot → X) : |if symQueryEq Q z then ∏ v, f v (z v) else 0| =
      if symQueryEq Q z then ∏ v, g v (z v) else 0 := by split_ifs <;> simp [hprod]
  simp_rw [hav]
  refine h.trans_eq ?_
  simp only [g,FiniteLaw.lpNorm,FiniteLaw.moment,abs_abs]
  ring

/-- Both normalized half marginals of the physical restriction are the
actual reference half law that appears in the paper's diagonal envelope. -/
theorem normalized_half_marginals :
    ((kappa μ (symQueryEq Q)).map (fun z (v : reservedCut.Half) => z v.1) = halfMarginal p ℓ) ∧
    ((kappa μ (symQueryEq Q)).map (fun z (v : reservedCut.Half) => z (reservedCut.flip v.1)) = halfMarginal p ℓ) := by
  have hη : eventMass μ (symQueryEq Q) ≠ 0 := by
    rw [eventMass_closed]
    have hlt : 1-1/(2:ℝ)^ℓ < 1 := sub_lt_self _ (by positivity)
    have hlo : 0 ≤ 1-1/(2:ℝ)^ℓ := by apply sub_nonneg.mpr; rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
    exact ne_of_gt (sub_pos.mpr (pow_lt_one₀ hlo hlt (by decide : (12:ℕ) ≠ 0)))
  obtain ⟨hplus,hminus⟩ := closed_marginals p ℓ
  constructor <;> apply DensityMoments.law_eq_of_expect <;> intro F <;> rw [FiniteLaw.expect_map,kappa_expect _ _ hη,← sum_restrictW_mul]
  · rw [show (∑ z, restrictW μ (symQueryEq Q) z * (F ∘ (fun z (v : reservedCut.Half) => z v.1)) z) = _ from hplus F]
    rw [← eventMass_closed p ℓ]; field_simp
  · rw [show (∑ z, restrictW μ (symQueryEq Q) z * (F ∘ (fun z (v : reservedCut.Half) => z (reservedCut.flip v.1))) z) = _ from hminus F]
    rw [← eventMass_closed p ℓ]; field_simp

end Sarkozy.RecordInduction.ClosedClique
