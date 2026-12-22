module

public import Supplement.PhysicalSharpChild

/-! The sharp expansion has only a fixed finite prefix of nontrivial prices.
A power saving beyond the cancellation exponent therefore absorbs its
convexity factor uniformly over all coupled terms. -/

@[expose] public section

open Filter Finset
open scoped Topology Classical

namespace Sarkozy.RecordInduction.BlockClosing

open Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.Comparison Sarkozy.DensityFibre
  Sarkozy.DensityUpgrade Sarkozy.EnvelopeEnergiesPaper Sarkozy.EnvelopeInputsBlock
  Sarkozy.FirstStagePaper Sarkozy.GramBracketPaper Sarkozy.PartVLaws

variable {Bk : Type} [Fintype Bk] [DecidableEq Bk] {blockOf : PaperJ0 → Bk}
  {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle}
  {spec : ∀ b, PaperBlockSpec blockOf b} {In : FirstStageInputs blockOf}
  {Gi : GramInputs blockOf spec}

variable (F : PhysicalRecords hW hMR hFour spec In Gi)
local notation "D" => F.toData

private noncomputable def prefixFactor (β : PaperAtom Bk) : ℝ :=
  1 + ∑ i, F.toData.FS.dconst 0 (.inl β) i

private theorem one_le_prefixFactor (β : PaperAtom Bk) : 1 ≤ prefixFactor F β :=
  le_add_of_nonneg_right (sum_nonneg fun i _ => F.toData.FS.dconst_nonneg 0 (.inl β) i)

private theorem piece_le (L : ℕ) (b : BlockAtom (PaperAtom Bk) PaperJt L) (x : CPiece D L b) :
    cpieceW D L b x ≤ Sum.elim (prefixFactor F) (fun _ => 1) b * cpieceM D L b x := by
  rcases b with β | j
  · have hp := one_le_prefixFactor F β
    have hm := cpieceM_nonneg D L (.inl β) x
    suffices cpieceW D L (.inl β) x ≤ cpieceM D L (.inl β) x ∨
        cpieceW D L (.inl β) x ≤ prefixFactor F β * cpieceM D L (.inl β) x by
      rcases this with h | h
      · exact h.trans (le_mul_of_one_le_left hm hp)
      · exact h
    rcases x with (_ | a) | ⟨i, _ | t⟩
    · exact Or.inl le_rfl
    · exact Or.inl le_rfl
    · right
      have hi : F.toData.FS.dconst 0 (.inl β) i ≤ ∑ j, F.toData.FS.dconst 0 (.inl β) j :=
        single_le_sum (fun j _ => F.toData.FS.dconst_nonneg 0 (.inl β) j) (mem_univ i)
      have hi' : F.toData.FS.dconst L (.inl β) i ≤ 2 * prefixFactor F β := by
        change F.toData.FS.dconst 0 (.inl β) i ≤ 2 * prefixFactor F β
        unfold prefixFactor
        linarith [F.toData.FS.dconst_nonneg 0 (.inl β) i]
      have hmass := TheoremCBlock.ComparisonData.mass_nonneg_of_nonneg (F.toData.FS.κ_pos L (.inl β) i).1
      change _ ≤ prefixFactor F β * (2 * _)
      exact (mul_le_mul_of_nonneg_left hi' hmass).trans_eq (by ring)
    · exact Or.inl le_rfl
  · rcases x with (_ | a) | ⟨i,t⟩
    · change (1 : ℝ) ≤ 1 * 1
      norm_num
    · exact nomatch a
    · exact nomatch i

/-- Total first-stage weight is bounded by a scale-independent multiple of the
remainder weight. All nontrivial sharp constants belong to prefix stages. -/
theorem coupled_weights_le : ∃ P : ℝ, 0 ≤ P ∧ ∀ L (f : ∀ b, CPiece D L b),
    ∏ b, cpieceW D L b (f b) ≤ P * ∏ b, cpieceM D L b (f b) := by
  refine ⟨∏ β, prefixFactor F β, prod_nonneg (fun β _ => zero_le_one.trans (one_le_prefixFactor F β)), ?_⟩
  intro L f
  have h := prod_le_prod₀ (s := univ) (fun b _ => cpieceW_nonneg D L b (f b))
    (fun b _ => piece_le F L b (f b))
  have hP : (∏ b : BlockAtom (PaperAtom Bk) PaperJt L, Sum.elim (prefixFactor F) (fun _ => 1) b) =
      ∏ β, prefixFactor F β := by
    rw [Fintype.prod_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, prod_const_one, mul_one]
  rwa [prod_mul_distrib, hP] at h

private noncomputable def rateEta (κ : ℝ) (L : ℕ) : ℝ := if L = 0 then 1 else (L : ℝ)^(-κ)

private theorem rateEta_pos (κ : ℝ) (L : ℕ) : 0 < rateEta κ L := by
  unfold rateEta
  split_ifs with h
  · norm_num
  · exact Real.rpow_pos_of_pos (by exact_mod_cast Nat.pos_of_ne_zero h) _

private theorem rateEta_tendsto {κ : ℝ} (hκ : 0 < κ) : Tendsto (rateEta κ) atTop (𝓝 0) := by
  apply ((tendsto_rpow_neg_atTop hκ).comp tendsto_natCast_atTop_atTop).congr'
  filter_upwards [eventually_ge_atTop 1] with L hL
  simp only [rateEta, ite_eq_right (show L ≠ 0 by omega), Function.comp_apply]

private theorem rate_absorb {κ σ' : ℝ} (hκ : κ = σ' - cancellationDecay) (hpos : 0 < κ)
    {L : ℕ} (hL : 1 ≤ L) :
    (1 + 1 / rateEta κ L)^(params.densityExponent-1) * (L : ℝ)^(-σ') ≤
      2 * (L : ℝ)^(-cancellationDecay) := by
  have hl : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hl' : (0 : ℝ) < L := lt_of_lt_of_le zero_lt_one hl
  have hx := Real.one_le_rpow hl hpos.le
  have h := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 1 + (L : ℝ) ^ κ)
    (by norm_num [params] : params.densityExponent - 1 ≤ 1)
  rw [Real.rpow_one] at h
  have he : 1 / rateEta κ L = (L : ℝ)^κ := by
    rw [rateEta, ite_eq_right (show L ≠ 0 by omega), Real.rpow_neg hl'.le, one_div, inv_inv]
  rw [he]
  calc
    _ ≤ (2 * (L : ℝ)^κ) * (L : ℝ)^(-σ') :=
      mul_le_mul_of_nonneg_right (h.trans (by linarith)) (Real.rpow_nonneg hl'.le _)
    _ = _ := by rw [mul_assoc, ← Real.rpow_add hl', show κ + -σ' = -cancellationDecay by linarith]

/-- A DC estimate with any power saving above the paper's cancellation exponent
implies the sharp comparison for every active term at a least counterexample. -/
theorem PhysicalRecords.sharpSquareComparison_of_rate {σ' K : ℝ} (hσ : cancellationDecay < σ')
    (hK : 0 ≤ K) (H : ∀ᶠ L : ℕ in atTop, ∀ (A : Finset ℤ), Admissible (blockScale * L) A →
      ∀ f : (∀ b, CPiece D L b),
        fibreModelError D L A f (sharpSquareEnergy F L A f (sharpChildCutoff F L f)) ≤
          K * (L : ℝ)^(-σ') * density (blockScale * L) A) : F.SharpSquareComparison := by
  obtain ⟨P,hP,hW⟩ := coupled_weights_le F
  let κ := σ' - cancellationDecay
  have hk : 0 < κ := sub_pos.mpr hσ
  refine ⟨rateEta κ,rateEta_pos κ,rateEta_tendsto hk,2 * P * K,by positivity,?_⟩
  filter_upwards [H, eventually_ge_atTop 1] with L he hL
  intro C _ _ A hA _ σ _ j _ f _ _
  let W := ∏ b, cpieceW D L b (f b)
  let M := ∏ b, cpieceM D L b (f b)
  let T := (1 + 1 / rateEta κ L)^(params.densityExponent-1)
  let α := density (blockScale * L) A
  have hW0 : 0 ≤ W := prod_nonneg fun b _ => cpieceW_nonneg D L b (f b)
  have hT : 0 ≤ T := Real.rpow_nonneg (by linarith [one_div_pos.mpr (rateEta_pos κ L)]) _
  have hα : 0 ≤ α := density_nonneg _ _
  have hrest := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (he A hA f) hT) hW0
  refine hrest.trans ?_
  change W * (T * (K * (L : ℝ)^(-σ') * α)) ≤ M * (2 * P * K * (L : ℝ)^(-cancellationDecay) * α)
  calc
    _ = W * (T * (L : ℝ)^(-σ')) * (K * α) := by ring
    _ ≤ (P * M) * (2 * (L : ℝ)^(-cancellationDecay)) * (K * α) :=
      mul_le_mul_of_nonneg_right (mul_le_mul (hW L f) (rate_absorb (κ := κ) rfl hk hL)
        (mul_nonneg hT (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        (mul_nonneg hP (prod_nonneg fun b _ => cpieceM_nonneg D L b (f b)))) (mul_nonneg hK hα)
    _ = _ := by ring

end Sarkozy.RecordInduction.BlockClosing
