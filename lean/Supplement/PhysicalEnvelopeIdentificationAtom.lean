module

public import Supplement.PhysicalEnvelopeIdentificationMoment
public import Supplement.RecordInduction
public import Sarkozy.DensityMoments.PrefixAllowance

/-! The density-induction mixed-moment estimates for the *selected* physical large-prime
clique coordinate: its exceptional record has price `12·2^{-8192}` and
its actual reserved diagonal envelope has unit price. -/

@[expose] public section

namespace Sarkozy.RecordInduction.ClosedClique
open Finset Sarkozy.CliqueDeletion Sarkozy.DensityMoments Sarkozy.PartV Sarkozy.PartVLaws
open Sarkozy.MainAnchor Sarkozy.BlockAnchor Sarkozy.CancellationSteps Sarkozy.RecordExpansion

variable {B : Type} [DecidableEq B] (blockOf : PaperJ0 → B) (q : PrefixCoord)

local notation "p" => Subtype.val (Subtype.val q)
local notation "Y" => AtomLabel paperM0 (paperAtomMap blockOf) (Sum.inl q)
local notation "X" => ZMod (p^(2*digitPairs))
local notation "μ" => cliqueIidLaw p digitPairs
local notation "Q" => MainAnchor.paperQueries
local notation "D" => cliqueDeletion blockOf q

private theorem mass_pos : 0 < closedMass digitPairs :=
  (prefixEta_nonneg digitPairs).trans_lt (six_lt_closed _ (by decide))

/-- Pulling the normalized physical exception back to its one prime coordinate
recovers precisely the normalized twelve-pair restriction. -/
theorem physical_kappa (hp : 2^16 ≤ p) : (D).κ = (kappa μ (symQueryEq Q)).map (labelMap blockOf q) := by
  let P := prefixAtomLaw blockOf q
  have em : eventMass P (symQueryEq Q) = eventMass μ (symQueryEq Q) := by
    rw [prefixAtomLaw_mass,prefixLaw,ite_eq_left hp]
  have hm : 0 < eventMass μ (symQueryEq Q) := (eventMass_closed p digitPairs).symm ▸ mass_pos
  apply DensityMoments.law_eq_of_expect
  intro H
  change (kappa P (symQueryEq Q)).expect H = _
  rw [kappa_expect _ _ ((em.trans_ne hm.ne')),FiniteLaw.expect_map,kappa_expect _ _ hm.ne',em]
  apply congrArg (fun r : ℝ => r / eventMass μ (symQueryEq Q))
  change (singletonAtomLaw (prefixRingEquiv blockOf q) (prefixLaw p)).expect _ = _
  rw [singletonAtomLaw_expect,prefixLaw,ite_eq_left hp]
  apply FiniteLaw.expect_congr
  intro z
  change (if symQueryEq Q (labelMap blockOf q z) then _ else 0) = _
  simp only [symQueryEq_labelMap,Function.comp_apply]

noncomputable def alphabet : X ≃ Y :=
  singletonLabelEquiv (prefixRingEquiv blockOf q) (prefixPoint blockOf q) (prefixPoint_unique blockOf q)

/-- The selected normalized deletion at the *actual* alphabet, including
its physical weight, at the published density exponent `θ=1.014587`. -/
theorem physical_spectator (hp : 2^16 ≤ p) (f : Slot → Y → ℝ) :
    |(D).ω * (D).κ.expect (fun z => ∏ v, f v (z v))| ≤
      (12 / (2:ℝ)^digitPairs) * ∏ v, (FiniteLaw.uniform Y).lpNorm (72/params.densityExponent) (f v) := by
  let e := alphabet blockOf q
  have h := closed_spectator p digitPairs (prefixCoord_ne_two q) hp (paperJ0_lt_P4 q.1) (fun v x => f v (e x))
  simp only [uniform_lpNorm_comp_equiv] at h
  have hs : (1200:ℝ)/17 ≤ 72/params.densityExponent := by norm_num [params]
  refine le_trans (le_of_eq ?_) (h.trans (mul_le_mul_of_nonneg_left (prod_le_prod₀
    (fun v _ => (FiniteLaw.uniform Y).lpNorm_nonneg _ (f v))
    (fun v _ => (FiniteLaw.uniform Y).lpNorm_mono (by norm_num) hs (f v))) (by positivity)))
  rw [physical_deleted_mass blockOf q hp,physical_kappa blockOf q hp,FiniteLaw.expect_map,
    kappa_expect _ _ ((eventMass_closed p digitPairs).trans_ne mass_pos.ne'),eventMass_closed]
  rw [← sum_restrictW_mul]
  apply congrArg abs
  rw [← mul_div_assoc,mul_div_cancel_left₀ _ mass_pos.ne']
  rfl

/-- On the actual 36-label half the normalized physical exception is the
transport of the manuscript's reference half law. -/
theorem physical_half (hp : 2^16 ≤ p) : ((D).κ.map (fun z (v : reservedCut.Half) => z v.1)) =
    (halfMarginal p digitPairs).map (fun x v => alphabet blockOf q (x v)) := by
  rw [physical_kappa blockOf q hp,← (normalized_half_marginals p digitPairs).1]
  apply DensityMoments.law_eq_of_expect
  intro H
  simp only [FiniteLaw.expect_map,Function.comp_def]
  rfl

private theorem env_expect {Z E : Type} [Fintype Z] [DecidableEq Z] [Nonempty Z]
    {L : FiniteLaw (Slot → Z)} {a : Z → Z → Prop} {queries : TheoremC.Queries E}
    (C : ComparisonLawPaper.DeletionInputs L a queries) (H : (Slot → Z) → ℝ) :
    C.env H = (C.κ.map (fun z (v : reservedCut.Half) => z v.1)).expect
      (fun x => H (reservedCut.join x x)) := rfl

/-- The physical diagonal envelope has the unit mixed moment at the
published exponent, on all 72 original slots. -/
theorem physical_diagonal (hp : 2^16 ≤ p) (f : Slot → Y → ℝ) :
    |(D).env (fun z => ∏ v, f v (z v))| ≤
      ∏ v, (FiniteLaw.uniform Y).lpNorm (72/params.densityExponent) (f v) := by
  let e := alphabet blockOf q
  have hm := (diagLaw_halfMarginal_moment p digitPairs (prefixCoord_ne_two q) hp (paperJ0_lt_P4 q.1)).mono_exponent
    (by norm_num) (by norm_num) (show (1200:ℝ)/17 ≤ 72/params.densityExponent by norm_num [params])
  have h := hm (fun v x => f v (e x))
  simp only [uniform_lpNorm_comp_equiv,one_mul] at h
  refine le_trans (le_of_eq ?_) h
  apply congrArg abs
  rw [env_expect]
  rw [physical_half blockOf q hp,FiniteLaw.expect_map,diagLaw,FiniteLaw.expect_map]
  apply FiniteLaw.expect_congr
  intro x
  apply prod_congr rfl
  intro v _
  congr 1
  change reservedCut.join (fun w => e (x w)) (fun w => e (x w)) v = e (x (halfIndex reservedCut v))
  unfold ReflectionCut.join halfIndex
  split_ifs <;> rfl

/-- The small-prime reference still uses six copied labels. All its
positive-mass exceptional outputs are reflection-fixed, so there is just
one equality event of mass 2⁻ᵐ. -/
theorem physical_small_mass (hp : p < 2^16) : (D).ω = 1/(2:ℝ)^digitPairs := by
  rw [cliqueDeletion_ω,prefixAtomLaw_mass,← prefixLaw_queryEq_small p hp (prefixCoord_ne_two q) (prefixCoord_mod_ne_three q)]
  exact sum_congr rfl (fun z _ => prefixLaw_restrict_eq p hp z)

/-- The small-prime positive spectator cost includes the actual alphabet
size raised to θ−1. -/
theorem physical_small_spectator (hp : p < 2^16) (f : Slot → Y → ℝ) :
    |(D).ω * (D).κ.expect (fun z => ∏ v, f v (z v))| ≤
      (1/(2:ℝ)^digitPairs * ((p^(2*digitPairs) : ℕ) : ℝ)^(params.densityExponent-1)) *
        ∏ v, (FiniteLaw.uniform Y).lpNorm (72/params.densityExponent) (f v) := by
  have hm := mixedLpBound_uniform_marginals_theta (D).κ (D).κ_unif
    (show 1 ≤ params.densityExponent by norm_num [params]) f
  have hcard : Fintype.card Y = p^(2*digitPairs) :=
    (Fintype.card_congr (alphabet blockOf q).symm).trans (ZMod.card _)
  rw [card_slot,hcard,Nat.cast_ofNat] at hm
  rw [abs_mul,abs_of_nonneg (D).ω_nonneg,physical_small_mass blockOf q hp,mul_assoc]
  exact mul_le_mul_of_nonneg_left hm (by positivity)

/-- The diagonal of any normalized physical clique exception is obtained by
copying the actual plus half. It has uniform one-slot marginals even below
the independent-draw cutoff. -/
theorem physical_small_diagonal (f : Slot → Y → ℝ) :
    |(D).env (fun z => ∏ v, f v (z v))| ≤
      ((p^(2*digitPairs) : ℕ) : ℝ)^(params.densityExponent-1) *
        ∏ v, (FiniteLaw.uniform Y).lpNorm (72/params.densityExponent) (f v) := by
  let L := (D).κ.map (fun z v => z (halfIndex reservedCut v).1)
  have hu : HasUniformMarginals L := by
    intro v g
    change ((D).κ.map _).expect _ = _
    rw [FiniteLaw.expect_map]
    exact (D).κ_unif _ g
  have hm := mixedLpBound_uniform_marginals_theta L hu
    (show 1 ≤ params.densityExponent by norm_num [params]) f
  have hcard : Fintype.card Y = p^(2*digitPairs) :=
    (Fintype.card_congr (alphabet blockOf q).symm).trans (ZMod.card _)
  rw [card_slot,hcard,Nat.cast_ofNat] at hm
  refine le_trans (le_of_eq ?_) hm
  apply congrArg abs
  rw [env_expect,FiniteLaw.expect_map]
  change (D).κ.expect _ = ((D).κ.map (fun z v => z (halfIndex reservedCut v).1)).expect _
  rw [FiniteLaw.expect_map]
  apply FiniteLaw.expect_congr
  intro z
  apply prod_congr rfl
  intro v _
  change f v (reservedCut.join (fun w => z w.1) (fun w => z w.1) v) = f v (z (halfIndex reservedCut v).1)
  unfold ReflectionCut.join halfIndex
  split_ifs <;> rfl

end Sarkozy.RecordInduction.ClosedClique
