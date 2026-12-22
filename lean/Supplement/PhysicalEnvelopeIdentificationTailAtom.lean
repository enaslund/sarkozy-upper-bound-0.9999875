module

public import Supplement.PhysicalEnvelopeIdentificationTailSum
public import Supplement.PhysicalEnvelopeIdentificationAccepted

/-! The record changes, diagonal envelopes and prices of the corrected twelve-query tail atom. -/
@[expose] public section

namespace Sarkozy.RecordInduction.TailIdentification

open Finset Sarkozy.TheoremC Sarkozy.RecordExpansion Sarkozy.PartV Sarkozy.PartVRecords
  Sarkozy.PartVLaws Sarkozy.TailPrices Sarkozy.UpperComparison Sarkozy.ComparisonLawPaper
  Sarkozy.MainFinalF1c

variable {p : ℕ} [Fact p.Prime] (w : Target.Weil) (h4 : P4 ≤ p)

/-- The one-way coefficient on each of the records selected for repair. -/
noncomputable def correctionConstant (e : ChangeType) :
    (i : UpIdx) → paperFate i = .changed → ℝ
  | (true,⟨t,φ⟩), h => (physicalGraph w h4 t φ h).toTailF7.toRepair.C e
  | (false,⟨t,φ⟩), h => (folded_ne_changed t φ h).elim

private theorem correctionConstant_nonneg (e : ChangeType) :
    ∀ i h, 0 ≤ correctionConstant w h4 e i h
  | (true,⟨t,φ⟩), h => (physicalGraph w h4 t φ h).toTailF7.toRepair.C_nonneg e
  | (false,⟨t,φ⟩), h => (folded_ne_changed t φ h).elim

/-- The contribution of a changed record to the unnormalized repair sum. -/
noncomputable def repairNumerator (i : UpIdx) (e : ChangeType) :=
  if h : paperFate i = .changed then upCoeff tailWeights (tailR p) i * correctionConstant w h4 e i h else 0

private theorem repairNumerator_nonneg (i : UpIdx) (e : ChangeType) : 0 ≤ repairNumerator w h4 i e := by
  unfold repairNumerator
  split_ifs with h
  · exact mul_nonneg (upCoeff_nonneg _ (tailR_nonneg p) i) (correctionConstant_nonneg w h4 e i h)
  · exact le_rfl

/-- The difference of the comparison and reference contributions, using the original
reference normalizer for both contributions. -/
noncomputable def atomRecordDelta (i : UpIdx) : SlotMeasure (ZMod p) :=
  (retained (tailR p) i / upPoly tailWeights (tailR p)) •
      signedIntegral (selectedComponent (tailNe w h4) (physicalReplacements w h4) i).weight -
    (upCoeff tailWeights (tailR p) i / upPoly tailWeights (tailR p)) •
      signedIntegral (upComponent (tailFieldLaws p (tailNe w h4)) i).weight

/-- The corrected record pays its normalized repair price. A deletion pays its normalized
reference mass in the symmetric part. -/
noncomputable def atomRecordPrice (i : UpIdx) (e : ChangeType) :=
  (repairNumerator w h4 i e +
    (if e = .sym ∧ paperFate i = .deleted then upCoeff tailWeights (tailR p) i else 0)) /
      upPoly tailWeights (tailR p)

theorem recordPrice_nonneg (i : UpIdx) (e : ChangeType) : 0 ≤ atomRecordPrice w h4 i e := by
  unfold atomRecordPrice
  apply div_nonneg (add_nonneg (repairNumerator_nonneg w h4 i e) _) (zero_le_one.trans (one_le_upPoly _ (tailR_nonneg p)))
  split_ifs
  · exact upCoeff_nonneg _ (tailR_nonneg p) i
  · exact le_rfl

/-- Every physical change has a reserved-cut bracket against the diagonal of its own old record. -/
theorem atomRecord_bracket (i : UpIdx) (e : ChangeType) :
    reservedCut.Bracket (atomRecordPrice w h4 i e • tailEnv p (tailNe w h4) i)
      (changePart e (atomRecordDelta w h4 i)) (atomRecordPrice w h4 i e • tailEnv p (tailNe w h4) i) := by
  let c := upCoeff tailWeights (tailR p) i / upPoly tailWeights (tailR p)
  have hcoef : 0 ≤ c := div_nonneg (upCoeff_nonneg _ (tailR_nonneg p) i)
    (zero_le_one.trans (one_le_upPoly _ (tailR_nonneg p)))
  cases h : paperFate i with
  | kept =>
    simp only [atomRecordDelta,atomRecordPrice,repairNumerator,retained,selectedComponent,h,
      reduceCtorEq,and_false,↓reduceIte,↓reduceDIte,add_zero,zero_div,sub_self,zero_smul,changePart_zero]
    exact DeletionInputs.zero_positive.bracket_self
  | changed =>
    obtain ⟨active,⟨t,φ⟩⟩ := i
    cases active
    · exact (folded_ne_changed t φ h).elim
    · let R := (physicalGraph w h4 t φ h).toTailF7.toRepair
      have hΔ : atomRecordDelta w h4 (true,⟨t,φ⟩) =
          c • (signedIntegral (emit R.lam (upEmission (t.1.pat φ.1) (t.2.pat φ.2))).weight -
               signedIntegral (upComponent (tailFieldLaws p (tailNe w h4)) (true,⟨t,φ⟩)).weight) := by
        simp only [atomRecordDelta,retained,selectedComponent,h,reduceCtorEq,↓reduceIte,↓reduceDIte,smul_sub]
        rfl
      have hπ : atomRecordPrice w h4 (true,⟨t,φ⟩) e = c * R.C e := by
        simp only [atomRecordPrice,repairNumerator,h,reduceCtorEq,and_false,↓reduceIte,↓reduceDIte,add_zero]
        change _ * R.C e / _ = _ / _ * R.C e
        ring
      rw [hΔ,changePart_smul,hπ,← smul_smul]
      exact bracket_smul (R.bracket e) hcoef
  | deleted =>
    let μ := signedIntegral (upComponent (tailFieldLaws p (tailNe w h4)) i).weight
    have hΔ : atomRecordDelta w h4 i = -(c • μ) := by
      simp only [atomRecordDelta,retained,h,↓reduceIte,zero_div,zero_smul,zero_sub]
      rfl
    have hs : IsSymmetricAt reservedCut (-(c • μ)) := by
      unfold IsSymmetricAt
      rw [reflect_neg, (tail_upComponent_symmetric p (tailNe w h4) i).smul c]
    cases e with
    | sym =>
      have hπ : atomRecordPrice w h4 i .sym = c := by simp [atomRecordPrice,repairNumerator,h,c]
      rw [hΔ,hπ]
      rw [show changePart .sym (-(c • μ)) = -(c • μ) from symPart_of_symmetric hs]
      exact tail_deleted_bracket p (tailNe w h4) i hcoef
    | skew =>
      have hπ : atomRecordPrice w h4 i .skew = 0 := by simp [atomRecordPrice,repairNumerator,h]
      rw [hπ,hΔ,zero_smul]
      rw [show changePart .skew (-(c • μ)) = 0 from MiddleComparison.Replacements.skewPart_of_symmetric hs]
      exact DeletionInputs.zero_positive.bracket_self

/-- Exact symmetric and skew price totals, retaining the reference normalizer. -/
theorem atomRecordPrice_sum (e : ChangeType) :
    ∑ i, atomRecordPrice w h4 i e =
      (repairCharge w h4 e + (if e = .sym then piDel (tailR p) else 0)) / upPoly tailWeights (tailR p) := by
  have hd : (∑ i, if e = .sym ∧ paperFate i = .deleted then upCoeff tailWeights (tailR p) i else 0) =
      (if e = .sym then piDel (tailR p) else 0) := by
    cases e
    · simp only [true_and,↓reduceIte]
      rw [← sum_filter,deletion_polynomial]
    · simp
  unfold atomRecordPrice
  rw [← sum_div,sum_add_distrib,hd]
  rfl

private theorem recordPrice_bounds :
    (∑ i, atomRecordPrice w h4 i .sym) ≤ kSTC * tailR p ^ 3 ∧
    (∑ i, atomRecordPrice w h4 i .skew) ≤ kATC * tailR p ^ 3 := by
  have hP := one_le_upPoly tailWeights (tailR_nonneg p)
  have hr (e : ChangeType) : 0 ≤ repairCharge w h4 e :=
    sum_nonneg fun i _ => repairNumerator_nonneg w h4 i e
  have hd : 0 ≤ piDel (tailR p) := by
    rw [← deletion_polynomial]
    exact sum_nonneg fun i _ => upCoeff_nonneg _ (tailR_nonneg p) i
  have hs := physical_repair_sum w h4 .sym
  have hdel := MainFinalF1c.piDel_le (tailR_nonneg p) (tailR_le h4)
  have ht := mul_le_mul_of_nonneg_right
    (by norm_num [kS,kSTC] : (2:ℝ)^102 + kS ≤ kSTC) (pow_nonneg (tailR_nonneg p) 3)
  rw [atomRecordPrice_sum, atomRecordPrice_sum]
  simp only [↓reduceIte,reduceCtorEq,add_zero]
  constructor
  · apply (div_le_self (add_nonneg (hr .sym) hd) hP).trans
    linarith only [hs,hdel,ht]
  · exact (div_le_self (hr .skew) hP).trans (physical_repair_sum w h4 .skew)

/-- The sum of all normalized signed record changes equals the change of the subprobability. -/
theorem atomRecordDelta_sum :
    acceptedMass p • signedIntegral (correctedTwelveLaw w h4).weight -
      signedIntegral (tailLaw p (tailNe w h4)).weight = ∑ i, atomRecordDelta w h4 i := by
  rw [physical_accepted_smul]
  change _ - signedIntegral (upperReference (tailFieldLaws p (tailNe w h4)) tailWeights (tailR_nonneg p)).weight = _
  rw [upperReference_eq, upperTilde, tildeMeasure, smul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by rw [smul_smul,inv_mul_eq_div]; rfl

/-- The twelve-query tail atom with the reference written in any provably equal form. -/
noncomputable def tailAtomFor (μ : SlotMeasure (ZMod p))
    (hμ : μ = signedIntegral (tailLaw p (tailNe w h4)).weight) : TailAtomInputs p (tailNe w h4) μ where
  ν := correctedTwelveLaw w h4
  acc := physical_accepted w h4
  w := acceptedMass p
  w_pos := acceptedMass_pos p
  T := UpIdx
  Δ := atomRecordDelta w h4
  change := by rw [hμ]; exact atomRecordDelta_sum w h4
  D i _ := tailEnv p (tailNe w h4) i
  D_prob i _ := (tail_envelope p (tailNe w h4) i).1
  D_diag i _ := (tail_envelope p (tailNe w h4) i).2.1
  D_unif i _ := (tail_envelope p (tailNe w h4) i).2.2
  πt := atomRecordPrice w h4
  πt_nonneg := recordPrice_nonneg w h4
  bracket := atomRecord_bracket w h4

/-- Physical twelve-query comparison data relative to the manuscript's tail reference. -/
noncomputable abbrev tailAtom :=
  tailAtomFor w h4 (signedIntegral (tailLaw p (tailNe w h4)).weight) rfl

/-- Symmetric tail price for any selection exponent. -/
theorem tailAtom_sym_price (a : ℝ) :
    (tailAtom w h4).toAtom.sprice ((p : ℝ) ^ (2*a)) ≤ kSTC * (p : ℝ) ^ (-((1/2-2*a)+1)) := by
  change ∑ i, atomRecordPrice w h4 i .sym * (p : ℝ) ^ (2*a) ≤ _
  rw [← sum_mul]
  exact price_le_of_poly h4 a (fun r => kSTC * r^3) (fun _ _ _ => le_rfl) (recordPrice_bounds w h4).1

/-- Skew tail price for any selection exponent. -/
theorem tailAtom_skew_price (a : ℝ) :
    (tailAtom w h4).toAtom.aprice ((p : ℝ) ^ (2*a)) ≤ kATC * (p : ℝ) ^ (-((1/2-2*a)+1)) := by
  change ∑ i, atomRecordPrice w h4 i .skew * (p : ℝ) ^ (2*a) ≤ _
  rw [← sum_mul]
  exact price_le_of_poly h4 a (fun r => kATC * r^3) (fun _ _ _ => le_rfl) (recordPrice_bounds w h4).2

end Sarkozy.RecordInduction.TailIdentification
