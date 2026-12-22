module

public import Supplement.PhysicalProductionMiddlePacket

/-! The three physical middle envelope packets. Wrapping retains the two original
fold diagonals. Either matching side uses its two folded companions at the side prices.
All other record laws and their combined norm prices agree. -/

@[expose] public section

namespace Sarkozy.RecordInduction.Production

open Finset Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.PartVRecords Sarkozy.Labellings Sarkozy.TheoremC
  Sarkozy.UpperComparison Sarkozy.Comparison Sarkozy.Structured Sarkozy.RecordExpansion
  Sarkozy.EnvelopeEnergiesPaper Sarkozy.MiddleComparison Sarkozy.SignedComponents
  Sarkozy.BlockFrame Sarkozy.BlockSpecPaper Sarkozy.FirstStagePaper Sarkozy.DensityUpgrade
  Sarkozy.MiddleRecords Sarkozy.CancellationSteps Sarkozy.MainAnchor
  Sarkozy.RecordInduction.Selected Sarkozy.RecordInduction.Selected.Repair

abbrev MiddleTag := Chg ⊕ Del

/-- The record whose reserved diagonal supplies each envelope, with the optional
one-layer fold companion used by the matching sides. -/
def middleEnvelopeIndex (companion : Bool) : MiddleTag → MidIdx
  | .inl (.inl j) => (!companion,⟨.D,foldPat j⟩)
  | .inl t => (true,chgPat t)
  | .inr d => (false,delPat d)

def middleConstantTag : MiddleTag → Bool
  | .inl (.inr (.inr (.inr _))) | .inr (.inr (.inl _)) => true
  | _ => false

def middleConstantTags : Finset MiddleTag := univ.filter fun t => middleConstantTag t

private theorem middle_tag_cases : ∀ c : Bool, ∀ t : MiddleTag,
    (middleEnvelopeIndex c t).2.1 ≠ .L ∧
    (t ∈ middleConstantTags ↔ (middleEnvelopeIndex c t).2.1 = .C) := by
  intro c t
  rw [middleConstantTags,mem_filter]
  rcases t with (j|s|j|k) | (j|k|g) <;> simp [middleConstantTag,middleEnvelopeIndex,chgPat,delPat]

variable {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    {D : FrameData X} {acc : X → X → Prop} {E : Type} {Q : Queries E}

noncomputable def middleEnvelopePrice (R : Replacements D acc Q) (fp : Fin 2 → ℝ) : MiddleTag → ℝ
  | .inl (.inl j) => fp j
  | t => R.piT t .sym + R.piT t .skew

theorem middleEnvelopePrice_nonneg (R : Replacements D acc Q) {fp : Fin 2 → ℝ}
    (hf : ∀ j, 0 ≤ fp j) (t : MiddleTag) : 0 ≤ middleEnvelopePrice R fp t := by
  rcases t with (j|t) | d
  · exact hf j
  all_goals exact add_nonneg (R.piT_nonneg _ _) (R.piT_nonneg _ _)

private theorem price_sum_constants (R : Replacements D acc Q) (fp : Fin 2 → ℝ) :
    (∑ t ∈ middleConstantTags, middleEnvelopePrice R fp t) = middleBadMass R := by
  have hd (d : Del) : R.piT (.inr d) .skew = 0 := rfl
  rw [middleConstantTags,Finset.sum_filter]
  simp only [Fintype.sum_sum_type,middleConstantTag,middleEnvelopePrice,
    Bool.false_eq_true,↓reduceIte,sum_const_zero,zero_add,add_zero,middleBadMass,hd,sum_add_distrib]

private noncomputable def otherGoodMass (R : Replacements D acc Q) (fp : Fin 2 → ℝ) : ℝ :=
  (∑ i, fp i) + (∑ i : Fin 2, (R.piT (.inl (.inr (.inl i))) .sym + R.piT (.inl (.inr (.inl i))) .skew)) +
    ∑ j : PType.Pat .R, R.piT (.inl (.inr (.inr (.inl j)))) .sym

private theorem extra_good_nonneg (R : Replacements D acc Q) {fp : Fin 2 → ℝ} (hf : ∀ i, 0 ≤ fp i) :
    0 ≤ otherGoodMass R fp :=
  add_nonneg (add_nonneg (sum_nonneg fun i _ => hf i)
    (sum_nonneg fun _ _ => add_nonneg (R.piT_nonneg _ _) (R.piT_nonneg _ _)))
    (sum_nonneg fun _ _ => R.piT_nonneg _ _)

private theorem price_sum_all (R : Replacements D acc Q) (fp : Fin 2 → ℝ) :
    ∑ t, middleEnvelopePrice R fp t = middleBaseMass R + otherGoodMass R fp + middleBadMass R := by
  have hd (d : Del) : R.piT (.inr d) .skew = 0 := rfl
  simp only [middleBaseMass,middleBadMass,otherGoodMass,Fintype.sum_sum_type,middleEnvelopePrice,
    hd,add_zero,sum_add_distrib]
  abel

/-- The physical middle log-size bound comes directly from the greedy block budget. -/
theorem physical_middle_log (b : Blk) (i : Fin 33) (hs : blockSite b = .inl i) :
    Real.log (Fintype.card (PartV.BlockLabel (primes b))) ≤ 570 := by
  have hc : Fintype.card (PartV.BlockLabel (primes b)) = ∏ j, primes b j := by
    simp only [PartV.BlockLabel,Fintype.card_pi,ZMod.card]
  rw [hc,Nat.cast_prod,Real.log_prod]
  · exact (PaperNumbers.paperCell_budget b).1 i hs
  · intro j _
    exact Nat.cast_ne_zero.mpr (Nat.Prime.ne_zero (Fact.out : (primes b j).Prime))

/-- The combined positive envelope has a unit mixed moment on each actual middle block at
the selected exponent. This simultaneously permits wrapping and both matching side prices. -/
theorem physical_middle_envelope_moment (b : Blk) (i : Fin 33) (hs : blockSite b = .inl i)
    (hne : MiddleNonempty (primes b)) (root : FiniteLaw (ZMod 6 × Fin 2 → PartV.BlockLabel (primes b)))
    (C : FoldComponents (primes b) hne) (companion : Bool) (fp : Fin 2 → ℝ) (hf : ∀ j, 0 ≤ fp j) :
    let r := 1/Real.sqrt (blockLeast b:ℝ)
    let κ := ChosenMiddle.prices i
    let R := (ofFoldM (primes b) (classThree_blockPrimes b) hne root (pieceWeights i) (pieceInputs i)
      (by positivity : 0 ≤ r) (firstInputs.bmin b) C MainFinal2.tPaper MainFinal2.tPaper_nonneg
      MainFinal2.tPaper_le_one (firstInputs.bmin b) κ.sF κ.aF κ.ℓ κ.sE κ.aE).toReplacements
    let μ := fun t => middleDiagonal (middleBlockFieldLaws (primes b) hne root) (middleEnvelopeIndex companion t)
    let c := middleEnvelopePrice R fp
    ∀ htot : 0 < ∑ t, c t, MixedLpBound
      (weightedCompletion c (middleEnvelopePrice_nonneg R hf) htot μ) (72/blockGateTheta) 1 := by
  intro r κ R μ c htot
  have hp : ∀ j, 64 ≤ primes b j := fun j =>
    ((by decide : 64 ≤ 2^24).trans (two_pow_24_le_blockLeast b)).trans (blockLeast_le b j)
  have hcard : 2 ≤ Fintype.card (PartV.BlockLabel (primes b)) := by
    change 2 ≤ Fintype.card (∀ j, ZMod (primes b j))
    obtain ⟨j,_⟩ := blockLeast_mem b
    apply Fintype.one_lt_card_iff.mpr
    exact ⟨fun _ => 0,fun _ => 1,fun e => (zero_ne_one : (0:ZMod (primes b j)) ≠ 1) (congrFun e j)⟩
  apply middle_record_packet hcard (physical_middle_log b i hs) middleConstantTags c _ htot μ
  · intro t _
    exact middle_diagonal_uniform (primes b) hne root _ (middle_tag_cases companion t).1
  · intro t ht
    exact middle_diagonal_L66 (primes b) hne root hp _ (middle_tag_cases companion t).1
      (fun e => ht ((middle_tag_cases companion t).2.mpr e))
  · have hstart := siteStart_le_blockLeast b
    rw [hs] at hstart
    dsimp only [c]
    rw [price_sum_constants,price_sum_all]
    exact physical_middle_bad_fraction i hstart hne root C (extra_good_nonneg R hf)

end Sarkozy.RecordInduction.Production
