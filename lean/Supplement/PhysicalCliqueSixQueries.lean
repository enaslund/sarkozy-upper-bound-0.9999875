module

public import Supplement.PhysicalEnvelopeIdentificationAtom

/-! The six-query restriction of the independent-draw law on the actual
singleton-block alphabet, with both marginals used in its signed brackets. -/
@[expose] public section
namespace Sarkozy.RecordInduction.PaperClique
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024
open Finset Sarkozy.TheoremC Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.CliqueDeletion Sarkozy.DensityMoments
open Sarkozy.MainAnchor Sarkozy.BlockAnchor Sarkozy.CancellationSteps Sarkozy.RecordExpansion
open Sarkozy.ComparisonLawPaper Sarkozy.UpperComparison

variable {B : Type} [DecidableEq B] (blockOf : PaperJ0 → B) (q : PrefixCoord)
local notation "p" => Subtype.val (Subtype.val q)
local notation "Y" => AtomLabel paperM0 (paperAtomMap blockOf) (Sum.inl q)
local notation "X" => ZMod (p^(2*digitPairs))
local notation "P" => prefixAtomLaw blockOf q
local notation "Q" => MainAnchor.paperQueries
local notation "C" => cliqueDeletion blockOf q
local notation "H" => FiniteLaw.map (ComparisonLawPaper.DeletionInputs.κ (cliqueDeletion blockOf q)) (fun z (v : reservedCut.Half) => z (Subtype.val v))
local notation "η" => prefixEta digitPairs

omit [DecidableEq B] in
theorem query_labelMap (z : Slot → X) :
    queryEq Q (labelMap blockOf q z) ↔ queryEq Q z := by
  unfold queryEq labelMap
  simp only [labelMap_eq_iff blockOf q]

theorem query_restriction (hp : 2^16 ≤ p) (F : (Slot → Y) → ℝ) :
    ∑ z, restrictW P (queryEq Q) z * F z =
      ∑ z, deletedWeight p digitPairs z * F (labelMap blockOf q z) := by
  rw [sum_restrictW_mul]
  unfold prefixAtomLaw
  rw [singletonAtomLaw_expect,prefixLaw,ite_eq_left hp]
  change (cliqueIidLaw p digitPairs).expect (fun z => if queryEq Q (labelMap blockOf q z) then _ else 0) = _
  simp_rw [query_labelMap]
  rw [←sum_restrictW_mul]
  apply sum_congr rfl
  intro z _
  simp only [restrictW,deletedWeight,queryEq,QueryEq,CliqueDeletion.paperQueries_source_eq,CliqueDeletion.paperQueries_target_eq]

theorem query_mass (hp : 2^16 ≤ p) : eventMass P (queryEq Q) = η := by
  have h := query_restriction blockOf q hp (fun _ => 1)
  simp only [mul_one] at h
  exact h.trans (by simpa only [mul_one,FiniteLaw.expect_const] using deletion_plus p digitPairs (fun _ => 1))

theorem query_marginals (hp : 2^16 ≤ p) :
    DeletionMarginals reservedCut (restrictW P (queryEq Q)) η H := by
  have h := deletion_marginals_iid p digitPairs
  rw [ClosedClique.physical_half blockOf q hp]
  constructor <;> intro F <;> rw [query_restriction blockOf q hp,FiniteLaw.expect_map]
  · exact h.1 (fun x => F fun v => ClosedClique.alphabet blockOf q (x v))
  · exact h.2 (fun x => F fun v => ClosedClique.alphabet blockOf q (x v))

private theorem signed_brackets {Z : Type} [Fintype Z] [DecidableEq Z] (D : FiniteLaw (Slot → Z))
    (e : (Slot → Z) → ℝ) (he : ∀ z, 0 ≤ e z) {a : ℝ} (ha : 0 ≤ a)
    (hm : DeletionMarginals reservedCut e a (D.map fun z (v : reservedCut.Half) => z v.1)) (t : ChangeType) :
    let M := a • reservedCut.diagonalLaw (plusMarginal reservedCut D.weight)
    reservedCut.Bracket M (changePart t (-signedIntegral e)) M := by
  apply bracket_of_norm_bound reservedCut (plusMarginal_nonneg reservedCut D.nonneg) ha
  intro F G
  have bound := deletion_sym_skew_le reservedCut he ha hm F G
  let m := D.map fun z (v : reservedCut.Half) => z v.1
  have norm (f : (reservedCut.Half → Z) → ℝ) : halfL2 m f =
      Real.sqrt (∑ x, plusMarginal reservedCut D.weight x * (f x*f x)) := by
    rw [halfL2,FiniteLaw.expect_map]
    unfold plusMarginal
    rw [sum_marginal_mul]
    simp only [FiniteLaw.expect,pow_two,Function.comp_apply]
  have neg (f g : (reservedCut.Half → Z) → ℝ) :
      reservedCut.form (-signedIntegral e) f g = -reservedCut.form (signedIntegral e) f g := rfl
  cases t
  · change |reservedCut.form (symPart reservedCut (-signedIntegral e)) F G| ≤ _
    rw [form_symPart,neg,neg,←neg_add,neg_div,abs_neg, mul_assoc,←norm,←norm]
    exact bound.1
  · change |reservedCut.form (skewPart reservedCut (-signedIntegral e)) F G| ≤ _
    rw [form_skewPart,neg,neg, show ∀ x y : ℝ, -x - -y = -(x-y) from fun _ _ => by ring,
      neg_div,abs_neg,mul_assoc,←norm,←norm]
    exact bound.2

/-- The two signed parts of the actual asymmetric deletion both use the
diagonal of the reference half-law at price η. -/
theorem query_brackets (hp : 2^16 ≤ p) (t : ChangeType) :
    reservedCut.Bracket (η • (C).env) (changePart t (-(signedIntegral (restrictW P (queryEq Q)))))
      (η • (C).env) :=
  signed_brackets (C).κ _ (restrictW_nonneg P (queryEq Q)) (prefixEta_nonneg _) (query_marginals blockOf q hp) t

end Sarkozy.RecordInduction.PaperClique
