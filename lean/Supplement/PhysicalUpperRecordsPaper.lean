module

public import Supplement.PhysicalUpperRecords

/-! Assembly of the published physical comparison directly from the upper repair
laws, together with the other prefix and tail atoms. -/

@[expose] public section

open Finset

namespace Sarkozy.RecordInduction.Selected.Repair

open Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.CancellationSteps Sarkozy.BlockSpecPaper
  Sarkozy.FirstStagePaper Sarkozy.BlockAnchor Sarkozy.MainTarget Sarkozy.MainAnchor
  Sarkozy.TheoremC Sarkozy.TheoremCBlock Sarkozy.UpperComparison Sarkozy.RecordExpansion
  Sarkozy.ComparisonLawPaper Sarkozy.BlockFrame Sarkozy.HsumProof

noncomputable abbrev blockMap := paperBlockOf PaperNumbers.paperCell
noncomputable abbrev firstInputs := paperIn PaperNumbers.paperCell

variable (hW : Target.Weil) (hMR : Target.MovingRoot) (hFour : Target.FourCycle) (A : LocalInputs)
noncomputable abbrev prefixReference := v2Reference blockMap hW (spec A hW) (TailCorrCore.tailInputsCorr hW hMR hFour)
noncomputable abbrev PrefixAtom (β : PartVLaws.PaperAtom Blk) :=
  AtomComparison (paperLam blockMap hW (spec A hW) (TailCorrCore.tailInputsCorr hW hMR hFour) firstInputs β)
    (paperPrefixAccepted blockMap β) paperQueries

theorem site (b : UpperPrice.UpperBlock) : blockSite b.2.val = .inr b.1 := (mem_filter.mp b.2.property).2

noncomputable abbrev upperConfig (b : UpperPrice.UpperBlock) := UpperScale.block A.upperBands b.2.val b.1 (site b)
noncomputable abbrev UpperLayer (b : UpperPrice.UpperBlock) :=
  UpperRepair.Records (primes b.2.val) (upperNe hW (upperConfig A b)) (BlockSpecPaper.blockScale b.2.val)

structure Family where
  upper : ∀ b, UpperLayer hW A b
  ledger : ∀ b t, (∑ j ∈ changedOf t, (upper b).cs j) ≤ ((UpperPrice.stateCap b.1 t).1 : ℝ) ∧
    (∑ j ∈ changedOf t, (upper b).ca j) ≤ ((UpperPrice.stateCap b.1 t).2 : ℝ)
  clique : ∀ q, PrefixAtom hW hMR hFour A (.inl q)
  middle : ∀ b : Blk, ∀ i : Fin 33, blockSite b = .inl i → PrefixAtom hW hMR hFour A (.inr b)
  tail : ∀ (q : ℕ) [Fact q.Prime] (hq : PartV.P4 ≤ q), TailAtomInputs q (tailNe hW hq)
    (signedIntegral ((prefixReference hW hMR hFour A).μp q).weight)
  St : ℝ
  At : ℝ
  tailS : ∀ L, ∑ j : PaperJt L, (tail (paperTail L j) (P4_le_paperTail j)).toAtom.sprice
    (((paperTail L j : ℕ) : ℝ) ^ (2 * decay)) ≤ St
  tailA : ∀ L, ∑ j : PaperJt L, (tail (paperTail L j) (P4_le_paperTail j)).toAtom.aprice
    (((paperTail L j : ℕ) : ℝ) ^ (2 * decay)) ≤ At

variable {hW hMR hFour A} (I : Family hW hMR hFour A)

noncomputable def Family.raw (b : UpperPrice.UpperBlock) :=
  ((I.upper b).inputs (UpperScale.weights b.1) (blockScale_pos b.2.val).le).toAtom (blockScale_pos b.2.val)

theorem oldLaw (b : UpperPrice.UpperBlock) :
    signedIntegral (upperBlockReference (primes b.2.val) (upperNe hW (upperConfig A b))
      (UpperScale.weights b.1) (blockScale_pos b.2.val).le).weight =
      paperLam blockMap hW (spec A hW) (TailCorrCore.tailInputsCorr hW hMR hFour) firstInputs (.inr b.2.val) := by
  change _ = specLam hW firstInputs (spec A hW b.2.val)
  rw [spec_upper_record A hW b.2.val b.1 (site b)]
  exact upper_lam_eq hW firstInputs (upperConfig A b)

noncomputable def Family.upperAtom (b : UpperPrice.UpperBlock) : PrefixAtom hW hMR hFour A (.inr b.2.val) :=
  ((I.raw b).mono (fun x y h => (paperPrefixAccepted_inr_iff blockMap x y).mpr h)).congrLam
    (oldLaw (hW := hW) (hMR := hMR) (hFour := hFour) (A := A) b)

noncomputable def Family.blockAt (b : Blk) : (v : Site) → blockSite b = v → PrefixAtom hW hMR hFour A (.inr b)
  | .inl i, hs => I.middle b i hs
  | .inr i, hs => I.upperAtom ⟨i, b, mem_filter.mpr ⟨mem_univ _, hs⟩⟩

noncomputable def Family.pre : ∀ β, PrefixAtom hW hMR hFour A β
  | .inl q => I.clique q
  | .inr b => I.blockAt b (blockSite b) rfl

theorem Family.pre_upper (b : UpperPrice.UpperBlock) : I.pre (.inr b.2.val) = I.upperAtom b := by
  change I.blockAt b.2.val (blockSite b.2.val) rfl = _
  have aux (v : Site) (hv : blockSite b.2.val = v) (hi : v = .inr b.1) :
      I.blockAt b.2.val v hv = I.upperAtom b := by
    cases v with
    | inl i => cases hi
    | inr i => cases Sum.inr.inj hi; rfl
  exact aux _ rfl (site b)

noncomputable def Family.comparison :
    ComparisonLaw decay paperM0 (paperAtomMap blockMap) paperTail (paperSelAt (paperAtomMap blockMap) decay)
      paperPP paperEP paperQueries (firstStagePaper blockMap decay (paperSelAt (paperAtomMap blockMap) decay)
        hW (spec A hW) (TailCorrCore.tailInputsCorr hW hMR hFour) firstInputs) :=
  comparisonLawOfAtoms decay paperM0 (paperAtomMap blockMap) paperTail
    (paperSelAt (paperAtomMap blockMap) decay) (prefixReference hW hMR hFour A)
    (Fin 2) tagCut tagCut_family (firstChamberCut 0) firstChamberCut_zero_family
    (paperStage blockMap hW (spec A hW) (TailCorrCore.tailInputsCorr hW hMR hFour) firstInputs)
    paperPP paperEP paperQueries I.pre (fun L j => (I.tail (paperTail L j) (P4_le_paperTail j)).toAtom)
    (fun L j => (I.tail (paperTail L j) (P4_le_paperTail j)).toAtom_single)
    (fun L j i h => (I.tail (paperTail L j) (P4_le_paperTail j)).toAtom_mixing hW h i)
    I.St I.At I.tailS I.tailA

noncomputable def Family.symPrice (b : Blk) : ℝ := (I.pre (.inr b)).sprice (UpperPrice.selection b)
noncomputable def Family.skewPrice (b : Blk) : ℝ := (I.pre (.inr b)).aprice (UpperPrice.selection b)

/-- At every upper block the *actual* comparison prices of the constructed record
law are exactly the normalized symmetric and skew ledger sums. -/
theorem Family.upper_prices (b : UpperPrice.UpperBlock) :
    let U := I.upper b
    let L := upperLedger (UpperScale.weights b.1) U.cs U.ca U.cs_nonneg U.ca_nonneg
    let r := BlockSpecPaper.blockScale b.2.val
    (I.symPrice b.2.val, I.skewPrice b.2.val) =
      ((∑ j, L.symCoef r j) / upPoly (UpperScale.weights b.1) r * UpperPrice.selection b.2.val,
       (∑ j, L.skewCoef r j) / upPoly (UpperScale.weights b.1) r * UpperPrice.selection b.2.val) := by
  dsimp only
  rw [Family.symPrice, Family.skewPrice, I.pre_upper, Family.upperAtom, AtomComparison.congrLam_sprice,
    AtomComparison.congrLam_aprice, MainFinal.mono_sprice, MainFinal.mono_aprice, Family.raw,
    UpperAtomInputs.toAtom_sprice, UpperAtomInputs.toAtom_aprice]
  let U := I.upper b
  let r := BlockSpecPaper.blockScale b.2.val
  let W := UpperScale.weights b.1
  let L := upperLedger W U.cs U.ca U.cs_nonneg U.ca_nonneg
  have hs (j : UpIdx) : (U.inputs W (blockScale_pos _).le).piT j .sym = L.symCoef r j / upPoly W r :=
    congrArg Prod.fst (U.prices W (blockScale_pos _).le j)
  have ha (j : UpIdx) : (U.inputs W (blockScale_pos _).le).piT j .skew = L.skewCoef r j / upPoly W r :=
    congrArg Prod.snd (U.prices W (blockScale_pos _).le j)
  have total (f c : UpIdx → ℝ) (hf : ∀ j, f j = c j / upPoly W r) :
      (∑ j, f j * UpperPrice.selection b.2.val) =
      (∑ j, c j) / upPoly W r * UpperPrice.selection b.2.val := by
    rw [← sum_mul, sum_div]
    exact congrArg (· * UpperPrice.selection b.2.val) (sum_congr rfl fun j _ => hf j)
  exact Prod.ext (total _ _ hs) (total _ _ ha)

theorem Family.localPrices : UpperPrice.LocalPrices I.symPrice I.skewPrice := by
  refine ⟨fun i b hb => ?_⟩
  let u : UpperPrice.UpperBlock := ⟨i,b,hb⟩
  exact ⟨(I.upper u).cs, (I.upper u).ca, (I.upper u).cs_nonneg, (I.upper u).ca_nonneg,
    I.ledger u, (congrArg Prod.fst (I.upper_prices u)).le, (congrArg Prod.snd (I.upper_prices u)).le⟩

end Sarkozy.RecordInduction.Selected.Repair
