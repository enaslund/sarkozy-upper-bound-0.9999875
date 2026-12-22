module

public import Supplement.PhysicalTail
public import Sarkozy.PartVLaws.RecordedMiddle
public import Sarkozy.PaperNumbers.Budget
public import Sarkozy.BlockRows.MiddleCert
public import Sarkozy.BlockInputs.FoldDensity
public import Supplement.UpperScaleAnalytic

/-!
# The sharp induction on the published block laws

The paper's 33 middle records use six individual-square roots and a final
coherent root. The 301 low upper bands use the cross-weighted completion records. Their row constants and all nonroot layer caps agree exactly
with the corresponding ALLp records. This identifies which per-prime estimates
can be reused without asking for sharper estimates at a changed coefficient.
-/

@[expose] public section

namespace Sarkozy.RecordInduction.Selected

open Sarkozy.PartV Sarkozy.FiveType Sarkozy.PartVLaws Sarkozy.CancellationSteps
  Sarkozy.BlockSpecPaper Sarkozy.MiddleRecords Sarkozy.BlockRows Sarkozy.BlockInputs
  Sarkozy.BlockAdapter Sarkozy.FirstStagePaper Sarkozy.GramBracketPaper Sarkozy.Comparison Sarkozy.Functional

/-- Shapes of the two-layer root, with the coherent parameters fixed by the record. -/
inductive Root where
  | uniform
  | individual (u : ℚ)
  | coherent

def root (i : Fin 33) : Root :=
  match pieceRoot i with
  | .uniform => .uniform
  | .individualSquare u => .individual u
  | .coherent _ _ => .coherent

def Root.kind : Root → RootKind
  | .uniform => .uniform
  | .individual u => .individualSquare u
  | .coherent => .coherent (67/40) (1/100)

/-- In particular, fixing the coherent parameters loses no information on any piece. -/
theorem root_kind : ∀ i, (root i).kind = pieceRoot i := by decide +kernel

section Law

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  (pr : ι → ℕ) [∀ j, Fact (pr j).Prime] (hne : MiddleNonempty pr)

noncomputable def Root.law : Root → FiniteLaw (ZMod 6 × Fin 2 → BlockLabel pr)
  | .uniform => uniformRoot pr hne
  | .individual u => individualBlockRoot pr u hne.L2
  | .coherent => coherentBlockRoot pr CoherentDictionary.dictionary39 (67/40)
      (by norm_num : (0 : ℚ) < 1/100) hne.L2

noncomputable def Root.datum : Root → Datum (Fin 2 → BlockLabel pr)
  | .uniform => fieldDatum (middleBlock_datumHyp₂ pr hne)
  | .individual u => fieldDatum (middleBlock_datumHyp₂_individual pr hne u)
  | .coherent => fieldDatum (middleBlock_datumHyp₂_coherent pr hne
      CoherentDictionary.dictionary39 CoherentDictionary.dictionary39_invariant (67/40)
      (by norm_num : (0 : ℚ) < 1/100))

/-- Two-layer rows only read the matching and fold laws even on the coherent piece. -/
theorem root_rows (s : Root) (f h r : ℝ) :
    RowBounds (s.datum pr hne) f h r ↔
    RowBounds (fieldDatum (middleBlock_datumHyp₂ pr hne)) f h r := by
  cases s with
  | uniform => exact Iff.rfl
  | individual u => exact rowBounds_individual_iff pr hne u f h r
  | coherent =>
    simp only [Root.datum, RowBounds, fieldDatum, datumOf]

end Law

private theorem shared_record : ∀ i : Fin 33,
    let a := AllpData.allpRecord i
    let s := CompletionData.record i
    a.f₁ = s.f₁ ∧ a.f₂ = s.f₂ ∧ a.h₁ = s.h₁ ∧ a.h₂ = s.h₂ ∧
    a.kD = s.kD ∧ a.kE = s.kE := by decide +kernel

abbrev Blk := PaperBlock PaperNumbers.paperCell
noncomputable abbrev primes (b : Blk) := blockPrimes (paperBlockOf PaperNumbers.paperCell) b

/-- The three selected middle root inequalities at the checked record's coefficients.
The one-layer root uses the same field law on each piece. -/
structure RootBounds (b : Blk) (i : Fin 33) (hne : MiddleNonempty (primes b)) (s : Root) :
    Prop where
  two : RootEnvelope (s.datum (primes b) hne) (pieceInputs i).d (BlockSpecPaper.blockScale b)
  one : RootEnvelope (fieldDatum (middleBlock_datumHyp₁ (primes b) hne))
    (pieceInputs i).d₁ (BlockSpecPaper.blockScale b)
  layer : let F := middleBlockFieldLaws (primes b) hne (s.law (primes b) hne)
    reservedCut.Below
      (-((pieceInputs i).k .L * BlockSpecPaper.blockScale b) • signedIntegral (midComponent F (false, ⟨.L, ()⟩)).weight)
      (signedIntegral (midComponent F (true, ⟨.L, ()⟩)).weight)

/-- Remaining local estimates for the selected law on the paper's partition. -/
structure LocalInputs : Prop where
  middleRows : ∀ i, MiddleRowCert i
  middleFold : ∀ i, MiddleFoldCut i
  middleRoot : ∀ b i, blockSite b = .inl i → ∀ hne, RootBounds b i hne (root i)
  upperBands : UpperScale.BandInputs

theorem rows (A : LocalInputs) (b : Blk) (i : Fin 33) (hs : blockSite b = .inl i)
    (hne : MiddleNonempty (primes b)) (s : Root) :
    RowBounds (s.datum (primes b) hne) (pieceInputs i).f₂ (pieceInputs i).h₂ (BlockSpecPaper.blockScale b) ∧
    RowBounds (fieldDatum (middleBlock_datumHyp₁ (primes b) hne)) (pieceInputs i).f₁
      (pieceInputs i).h₁ (BlockSpecPaper.blockScale b) := by
  have h := middleBlockRows_of_cert (A.middleRows i) _ (primes b) (blockLeast b)
    (blockPrimes_injective b) (fun j => (blockPrimes_mod_ge b j).1) (blockPrimes_mem_piece hs)
    ((PaperNumbers.paperCell_budget b).1 i hs) (blockLeast_le b) (blockLeast_mem b) hne
  obtain ⟨hf₁, hf₂, hh₁, hh₂, _, _⟩ := shared_record i
  rw [root_rows]
  simpa only [allpInputs, pieceInputs, CompletionRecord.inputs, hf₁, hf₂, hh₁, hh₂, BlockSpecPaper.blockScale]
    using h

theorem layers (A : LocalInputs) (b : Blk) (i : Fin 33) (hs : blockSite b = .inl i)
    (hne : MiddleNonempty (primes b)) (s : Root) (H : RootBounds b i hne s) :
    MiddleLayerCaps (middleBlockFieldLaws (primes b) hne (s.law (primes b) hne))
      (pieceInputs i).k (BlockSpecPaper.blockScale b) := by
  obtain ⟨_, _, _, _, hD, hE⟩ := shared_record i
  have h3 : ∀ j, primes b j % 4 = 3 := fun j => (blockPrimes_mod_ge b j).1
  have hpc := blockPrimes_mem_piece hs
  have hbud := (PaperNumbers.paperCell_budget b).1 i hs
  let F := middleBlockFieldLaws (primes b) hne (s.law (primes b) hne)
  have hsrc (t : PType) (φ : t.Pat) (ht : t = .S ∨ t = .R ∨ t = .C) :
      reservedCut.Below (-((allpInputs i).k t * BlockSpecPaper.blockScale b) •
        signedIntegral (midComponent F (false, ⟨t, φ⟩)).weight)
        (signedIntegral (midComponent F (true, ⟨t, φ⟩)).weight) :=
    Reserved.below_mono_coeff reservedCut (middleDiag_reserved_positive F t φ)
      (mul_le_mul_of_nonneg_right (capK_le i t) (blockScale_pos b).le)
      (layerCaps_SRC (primes b) (blockLeast b) (middleE21Caps_proved i) h3 hpc hbud
        (blockLeast_le b) (blockLeast_mem b) hne _ t φ ht)
  intro t φ
  cases t with
  | L => exact H.layer
  | D =>
    have hk : (allpInputs i).k .D = (pieceInputs i).k .D := congrArg (fun q : ℚ => (q : ℝ)) hD
    rw [← hk]
    exact foldLayerCaps_of_cert (middleFoldCert_of_cut (A.middleFold i)) (primes b)
      (blockLeast b) h3 hpc hbud (blockLeast_le b) (blockLeast_mem b) hne φ
  | S => simpa only [pieceInputs, allpInputs, CompletionRecord.inputs, CompletionRecord.k, hE]
      using hsrc .S φ (by simp)
  | R => simpa only [pieceInputs, allpInputs, CompletionRecord.inputs, CompletionRecord.k, hE]
      using hsrc .R φ (by simp)
  | C => simpa only [pieceInputs, allpInputs, CompletionRecord.inputs, CompletionRecord.k, hE]
      using hsrc .C φ (by simp)

noncomputable def middle (A : LocalInputs) (hW : Target.Weil) (b : Blk) (i : Fin 33)
    (hs : blockSite b = .inl i) (s : Root)
    (H : RootBounds b i (blockNonempty hW b) s) : PaperBlockSpec (paperBlockOf PaperNumbers.paperCell) b := by
  let hne := blockNonempty hW b
  have R := rows A b i hs hne s
  have C := layers A b i hs hne s H
  cases s with
  | uniform => exact .middleUniform (MiddleUniformInputs.ofPiece i hne (blockScale_pos b).le
      R.1 R.2 H.two H.one C)
  | individual u => exact .middleIndividual (MiddleIndividualInputs.ofPiece i hne u
      (blockScale_pos b).le R.1 R.2 H.two H.one C)
  | coherent => exact .middleCoherent (MiddleCoherentInputs.ofPiece i hne
      CoherentDictionary.dictionary39 CoherentDictionary.dictionary39_invariant (67/40) (1/100)
      (by norm_num) (blockScale_pos b).le R.1 R.2 H.two H.one C)

noncomputable def selectedSite (A : LocalInputs) (hW : Target.Weil) (b : Blk) :
    (v : Site) → blockSite b = v → PaperBlockSpec (paperBlockOf PaperNumbers.paperCell) b
  | .inl i, hs => middle A hW b i hs (root i) (A.middleRoot b i hs (blockNonempty hW b))
  | .inr k, hs => .upper (UpperScale.block A.upperBands b k hs)

/-- The block specification with the published weights, roots and cell rule. -/
noncomputable def spec (A : LocalInputs) (hW : Target.Weil) (b : Blk) :
    PaperBlockSpec (paperBlockOf PaperNumbers.paperCell) b :=
  selectedSite A hW b (blockSite b) rfl

private theorem middle_gates (A : LocalInputs) (hW : Target.Weil) (b : Blk) (i : Fin 33)
    (hs : blockSite b = .inl i) (s : Root) (H : RootBounds b i (blockNonempty hW b) s) :
    specProtects (middle A hW b i hs s H) ∧
      specScale (paperIn PaperNumbers.paperCell) (middle A hW b i hs s H) := by
  cases s <;> exact ⟨pieceWeights_protects i, blockScale_sq_mul b⟩

private theorem site_gates (A : LocalInputs) (hW : Target.Weil) (b : Blk) :
    ∀ v hs, specProtects (selectedSite A hW b v hs) ∧
      specScale (paperIn PaperNumbers.paperCell) (selectedSite A hW b v hs)
  | .inl i, hs => middle_gates A hW b i hs (root i) (A.middleRoot b i hs _)
  | .inr _, _ => ⟨trivial, trivial⟩

/-- The recorded protection inequality on every selected middle block. -/
theorem gramInputs (A : LocalInputs) (hW : Target.Weil) :
    GramInputs (paperBlockOf PaperNumbers.paperCell) (spec A hW) :=
  ⟨fun b => (site_gates A hW b _ rfl).1⟩

theorem scale (A : LocalInputs) (hW : Target.Weil) (b : Blk) :
    specScale (paperIn PaperNumbers.paperCell) (spec A hW b) :=
  (site_gates A hW b _ rfl).2

/-- Read the chosen root kind, weights and input caps from a middle specification. -/
def middleRecord {b : Blk} : PaperBlockSpec (paperBlockOf PaperNumbers.paperCell) b →
    Option (RootKind × MiddleWeights × MiddleInputs)
  | .upper _ => none
  | .middleUniform M => some (.uniform, M.W, M.I)
  | .middleIndividual M => some (.individualSquare M.u, M.W, M.I)
  | .middleCoherent M => some (.coherent M.u M.η, M.W, M.I)

private theorem middle_record (A : LocalInputs) (hW : Target.Weil) (b : Blk) (i : Fin 33)
    (hs : blockSite b = .inl i) (s : Root) (H : RootBounds b i (blockNonempty hW b) s) :
    middleRecord (middle A hW b i hs s H) = some (s.kind, pieceWeights i, pieceInputs i) := by
  cases s <;> rfl

/-- Reading the law at a middle site gives the published record for that very piece. -/
theorem spec_record (A : LocalInputs) (hW : Target.Weil) (b : Blk) (i : Fin 33)
    (hs : blockSite b = .inl i) :
    middleRecord (spec A hW b) = some (pieceRoot i, pieceWeights i, pieceInputs i) := by
  have aux (v : Site) (hv : blockSite b = v) (he : v = .inl i) :
      middleRecord (selectedSite A hW b v hv) = some (pieceRoot i, pieceWeights i, pieceInputs i) := by
    rcases v with j | k
    · cases Sum.inl.inj he
      rw [← root_kind]
      exact middle_record A hW b i hv (root i) (A.middleRoot b i hv _)
    · cases he
  exact aux _ rfl hs

/-- On an upper site the specification contains exactly the rescaled upper constructor. -/
theorem spec_upper_record (A : LocalInputs) (hW : Target.Weil) (b : Blk) (k : Fin 310)
    (hs : blockSite b = .inr k) :
    spec A hW b = .upper (UpperScale.block A.upperBands b k hs) := by
  have aux (v : Site) (hv : blockSite b = v) (he : v = .inr k) :
      selectedSite A hW b v hv = .upper (UpperScale.block A.upperBands b k hs) := by
    rcases v with i | j
    · cases he
    · cases Sum.inr.inj he
      rfl
  exact aux _ rfl hs

def upperWeights {b : Blk} : PaperBlockSpec (paperBlockOf PaperNumbers.paperCell) b →
    Option UpperWeights
  | .upper U => some U.W
  | _ => none

/-- Reading the upper weights from the physical prefix produces the table used by
the corrected normalizer and comparison prices in every band. -/
theorem spec_upper_weights (A : LocalInputs) (hW : Target.Weil) (b : Blk) (k : Fin 310)
    (hs : blockSite b = .inr k) :
    upperWeights (spec A hW b) = some (UpperScale.weights k) := by
  rw [spec_upper_record A hW b k hs]
  rfl

/-- The sharp conditional induction applied to the selected prefix and physical tail. -/
theorem powerSavingBound (A : LocalInputs)
    (hW : Target.Weil) (hMR : Target.MovingRoot) (hFour : Target.FourCycle)
    {l : PrimitiveLedger} (hl : l.Bounds)
    (e : Param.ClosingEstimates params (prefixedFunctional paperM0 paperTail
      (paperLaw paperM0 paperTail (paperPrefixLaw (paperBlockAtomsOf hW (spec A hW)))
        (tailFamilyFrom P4))) 6 l.L₀ l.J (wrapCost l) l.jointConstant) :
    Target.SarkozyBound Target.epsPaper :=
  physicalTail_powerSavingBound (paperBlockAtomsOf hW (spec A hW)) hW hMR hFour hl e

end Sarkozy.RecordInduction.Selected
