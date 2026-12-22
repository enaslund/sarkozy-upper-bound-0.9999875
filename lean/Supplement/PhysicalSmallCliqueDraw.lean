module

public import Supplement.PhysicalEnvelopeIdentificationAtom
public import Sarkozy.Variance.CharacterGraphLaw

/-! On a small square-clique prime the six queries and their mirrors compare
the same two chambers. Conditioning identifies their draws, leaving five
independent choices given the common affine clique. -/
@[expose] public section

namespace Sarkozy.RecordInduction.ClosedClique

open Finset Sarkozy.CliqueDeletion Sarkozy.DensityMoments Sarkozy.PartV Sarkozy.PartVLaws
open Sarkozy.MainAnchor Sarkozy.BlockAnchor Sarkozy.CancellationSteps Sarkozy.RecordExpansion

/-- Chamber labels after imposing the unique coincidence on the six-chamber law. -/
def smallDraw (v : Slot) : Chamber := if firstChamber v = 2 then 0 else firstChamber v

private theorem copied_eq {X : Type} (y : Chamber → X) :
    symQueryEq paperQueries (y ∘ firstChamber) ↔ y 0 = y 2 := by
  unfold symQueryEq
  simp only [Function.comp_apply, firstChamber_flip, or_self,
    Sarkozy.CliqueDeletion.paperQueries_source_eq, Sarkozy.CliqueDeletion.paperQueries_target_eq]
  change (∃ _ : Chamber, y 0 = y 2) ↔ _
  simp

variable (p : ℕ) [Fact p.Prime] (ℓ : ℕ)

private theorem expect_chamber_clique (Φ : (Slot → ZMod (p^(2*ℓ))) → ℝ) :
    (cliqueLaw p ℓ).expect Φ = (FiniteLaw.uniform (PrefixData p ℓ)).expect (fun d =>
      (FiniteLaw.uniform (Chamber → Fin ℓ → Bool)).expect (fun x =>
        Φ (fun v => prefixLabel p ℓ d (x (firstChamber v))))) := by
  unfold cliqueLaw affineChamberLaw
  rw [expect_chamberIidLaw]
  refine sum_congr rfl fun d _ => ?_
  congr 1
  have h := expect_pi_map (fun _ : Chamber => FiniteLaw.uniform (Fin ℓ → Bool))
    (fun _ => prefixLabel p ℓ d) (fun y : Chamber → ZMod (p^(2*ℓ)) => Φ (y ∘ firstChamber))
  rw [pi_uniform] at h
  beta_reduce
  change (FiniteLaw.pi (fun _ : Chamber => affineLabelLaw (unitSquares p ℓ) (clique p ℓ) (clique_nonempty p ℓ) d)).expect (fun y => Φ (y ∘ firstChamber)) = _
  refine Eq.trans ?_ h
  rw [affineLabelLaw_eq_map]

private theorem restricted_copy (Φ : (Slot → ZMod (p^(2*ℓ))) → ℝ) :
    (cliqueLaw p ℓ).expect (fun z => if symQueryEq paperQueries z then Φ z else 0) =
      (1/(2:ℝ)^ℓ) * (cliqueCopyLaw p ℓ smallDraw).expect Φ := by
  rw [expect_chamber_clique,cliqueCopyLaw,cliqueDrawLaw,FiniteLaw.expect_map,FiniteLaw.expect_map,
    FiniteLaw.expect_product,← FiniteLaw.expect_const_mul]
  apply FiniteLaw.expect_congr
  intro d
  let F (x : Chamber → Fin ℓ → Bool) := Φ (fun v => prefixLabel p ℓ d (x (firstChamber v)))
  have ev (x : Chamber → Fin ℓ → Bool) :
      symQueryEq paperQueries (fun v => prefixLabel p ℓ d (x (firstChamber v))) ↔ x 0 = x 2 :=
    (copied_eq (prefixLabel p ℓ d ∘ x)).trans (prefixLabel_injective p ℓ d).eq_iff
  simp only [ev]
  have h := Sarkozy.Variance.CharacterGraph.label_expect_identify (0 : Chamber) 2 (by decide) F
  simp only [Sarkozy.Variance.CharacterGraph.labelLaw,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] at h
  rw [h,one_div]
  congr 1
  apply FiniteLaw.expect_congr
  intro x
  apply congrArg Φ
  funext v
  dsimp only [F,Function.comp_apply]
  apply congrArg (prefixLabel p ℓ d)
  by_cases hv : firstChamber v = 2
  · simp [hv,smallDraw]
  · simp [hv,smallDraw,Function.update_of_ne]

variable {B : Type} [DecidableEq B] (blockOf : PaperJ0 → B) (q : PrefixCoord)
local notation "P" => Subtype.val (Subtype.val q)
local notation "Y" => AtomLabel paperM0 (paperAtomMap blockOf) (Sum.inl q)
local notation "D" => cliqueDeletion blockOf q

/-- The normalized exception in the physical atom is the affine five-draw law. -/
theorem physical_small_copy (hp : P < 2^16) :
    (D).κ = (cliqueCopyLaw P digitPairs smallDraw).map (labelMap blockOf q) := by
  have em := physical_small_mass blockOf q hp
  rw [cliqueDeletion_ω] at em
  have pos : 0 < (1/(2:ℝ)^digitPairs) := by positivity
  apply DensityMoments.law_eq_of_expect
  intro H
  change (kappa _ _).expect H = _
  rw [kappa_expect _ _ (em.trans_ne pos.ne'),em,FiniteLaw.expect_map]
  apply (div_eq_iff pos.ne').mpr
  change (singletonAtomLaw (prefixRingEquiv blockOf q) (prefixLaw P)).expect _ = _
  rw [singletonAtomLaw_expect,prefixLaw,ite_eq_right (not_le.mpr hp)]
  rw [mul_comm _ (1/(2:ℝ)^digitPairs)]
  refine Eq.trans (FiniteLaw.expect_congr _ (fun z => ?_)) (restricted_copy P digitPairs (H ∘ labelMap blockOf q))
  change (if symQueryEq paperQueries (labelMap blockOf q z) then _ else 0) = _
  simp only [symQueryEq_labelMap,Function.comp_apply]

private theorem diagonal_expect {Z E : Type} [Fintype Z] [DecidableEq Z] [Nonempty Z]
    {L : FiniteLaw (Slot → Z)} {a : Z → Z → Prop} {queries : TheoremC.Queries E}
    (C : ComparisonLawPaper.DeletionInputs L a queries) (H : (Slot → Z) → ℝ) :
    C.env H = (C.κ.map (fun z (v : reservedCut.Half) => z v.1)).expect
      (fun x => H (reservedCut.join x x)) := rfl

/-- The reserved diagonal operation fixes every output of the five-draw law. -/
theorem physical_small_env (hp : P < 2^16) (H : (Slot → Y) → ℝ) :
    (D).env H = (cliqueCopyLaw P digitPairs smallDraw).expect
      (fun z => H (fun v => alphabet blockOf q (z v))) := by
  rw [diagonal_expect,physical_small_copy blockOf q hp]
  simp only [cliqueCopyLaw,FiniteLaw.expect_map]
  apply FiniteLaw.expect_congr
  intro y
  apply congrArg H
  funext v
  unfold ReflectionCut.join
  split_ifs
  · rfl
  · change alphabet blockOf q (y (smallDraw (reservedCut.flip v))) = alphabet blockOf q (y (smallDraw v))
    rw [smallDraw,firstChamber_flip]; rfl

end Sarkozy.RecordInduction.ClosedClique
