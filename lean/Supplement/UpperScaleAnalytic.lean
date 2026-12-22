module

public import Supplement.UpperScaleRecords
public import Sarkozy.UpperCapsPaper.TablesProof
public import Sarkozy.BlockRows.Upper
public import Sarkozy.BlockInputs.Exchange
public import Sarkozy.PaperNumbers.Budget

/-! # Upper reflection positivity for the final rescaled law

Only the LL20 ordinary root and the LL22 reserved domination cap change on the
low bands. Each is supplied as a per-prime spectral estimate with its block
inflation at the new coefficient. All other chamber cuts and all row estimates
continue to use the recorded inputs.
-/

@[expose] public section

namespace Sarkozy.RecordInduction.UpperScale

open Sarkozy.PartV Sarkozy.FiveType Sarkozy.FiveType.TwoCoord Sarkozy.PartVLaws
  Sarkozy.BlockSpecPaper Sarkozy.BlockRows Sarkozy.BlockInputs Sarkozy.BlockAdapter
  Sarkozy.UpperCapsPaper Sarkozy.FirstStagePaper Sarkozy.Labellings

structure BandInputs : Prop where
  rows : ∀ k, UpperRowCert k
  observed : ∀ k, UpperObservedCertsP k
  layerLL : ∀ k, UpperBandLayerCap k .L .L (selectedLayer k)
  layersOther : ∀ k, CanonCert k .D .L ∧ CanonCert k .D .D ∧ CanonCert k .S .L ∧
    CanonCert k .D .S ∧ CanonCert k .D .R ∧ CanonCert k .D .C
  lowRoot : ∀ k : Fin 310, k.val < 301 → UpperBandRootCap k .L (ZMod 2) (rootCap k)
  highRoot : RootAnchorsA
  nonroot : NonrootAnchors

/-- For the five unchanged chamber cuts and the nine high LL20 cuts, use the
existing anchor estimates and their kernel-checked band inflation arithmetic. -/
theorem unchanged (A : BandInputs) (i : Fin 310) (c : Cap)
    (h : c ≠ .LL20 ∨ 301 ≤ i.val) : CapBand i c (capD i c) := by
  have ha : AnchorCap c (capRow i c).anchor (capRow i c).g (capRow i c).B := by
    by_cases hc : c = .LL20
    · subst c
      exact A.highRoot i (h.resolve_left (by simp))
    · rw [capRow_nonroot i c hc]
      split_ifs
      · exact (A.nonroot c hc).1
      · exact (A.nonroot c hc).2
  obtain ⟨hg, hB, hp, hsq, hX⟩ := capRow_side i c
  exact capBand_of_anchor ha (by exact_mod_cast hp) (by exact_mod_cast hg)
    (by exact_mod_cast hB) (by exact_mod_cast hX) (by exact_mod_cast hsq)
    (upperCapTables_holds i c)

theorem ordinary_prime (A : BandInputs) (i : Fin 310) (f : FieldTy) :
    UpperBandRootCap i f (ZMod 2) ((record i).ordinary f).d := by
  cases f with
  | L =>
    by_cases hi : i.val < 301
    · rw [root_d_low i hi]
      exact A.lowRoot i hi
    · rw [root_d_high i (Nat.le_of_not_gt hi)]
      exact unchanged A i .LL20 (.inr (Nat.le_of_not_gt hi))
  | F =>
    rw [ordinary_other i .F (by decide)]
    exact unchanged A i .FL21 (.inl (by decide))
  | E =>
    rw [ordinary_other i .E (by decide)]
    exact unchanged A i .EL21 (.inl (by decide))

theorem reserved_prime (A : BandInputs) (i : Fin 310) (f : FieldTy) :
    UpperBandRootCap i f Unit (UpperRecords.bandRes i f).d := by
  cases f with
  | L => exact unchanged A i .LL10 (.inl (by decide))
  | F => exact unchanged A i .FL11 (.inl (by decide))
  | E => exact unchanged A i .EL11 (.inl (by decide))

/-- The original LL22 estimate used by the row adapter follows by weakening the
new estimate. The state LL itself will be priced with the smaller coefficient. -/
theorem bandRows (A : BandInputs) (i : Fin 310) : UpperBandRows i := by
  have LL : CanonCert i .L .L := by
    unfold CanonCert
    rw [min_self]
    apply upperBandLayerCap_mono (A.layerLL i)
    change (selectedLayer i : ℝ) ≤ (((base i).cap .L .L : ℚ) : ℝ)
    exact_mod_cast layer_le_original i
  exact upperBandRows_of_nonEE (upperBandRowsNonEE_of_certs (upperBandRowsV2_of_cert (A.rows i))
    (upperLayerCerts_of_paper ⟨LL, A.layersOther i⟩)
    (upperObservedCaps_of_certs (upperObservedCerts_of_paper (A.observed i))))

abbrev Blk := PaperBlock PaperNumbers.paperCell
noncomputable abbrev primes (b : Blk) := blockPrimes (paperBlockOf PaperNumbers.paperCell) b

/-- Tensorization of the ordinary chamber estimate, at the selected coefficient
for the field type of this band. -/
theorem root20 (A : BandInputs) (b : Blk) (i : Fin 310) (hs : blockSite b = .inr i)
    (hne : UpperNonempty (primes b)) (f : FieldTy)
    (hRow : RowHyp0 (lam2 (upperBlockFieldLaws (primes b) hne)) f) :
    RootEnv (rowD0 (lam2 (upperBlockFieldLaws (primes b) hne)) f hRow)
      ((record i).ordinary f).d (BlockSpecPaper.blockScale b) := by
  obtain ⟨g, B, X, hg, hB, hX, hXk, hgX, hcap, hcert⟩ := ordinary_prime A i f
  have hband := blockPrimes_mem_band hs
  have hb := blockLeast_le b
  have hex := blockLeast_mem b
  have hbud := (PaperNumbers.paperCell_budget b).2 i hs
  have h3 : ∀ j, primes b j % 4 = 3 := fun j => (blockPrimes_mod_ge b j).1
  unfold BlockSpecPaper.blockScale
  rw [rpow_neg_half_eq]
  refine rootEnv_mono _ (inv_nonneg.mpr (Real.sqrt_nonneg _)) hcap ?_
  exact upper_root20_of_cutCaps (primes b) hne f hRow hg hB hX
    (band_side (primes b) (blockLeast b) hXk hband hex) (fun j => by exact_mod_cast hb j) hbud
    (fun j => gp_side hg hX hgX (le_trans hXk (by exact_mod_cast (hband j).1)))
    (fun j v => (hcert (primes b j) (h3 j) (hband j).1 (hband j).2 _ v).1)
    (fun j v => (hcert (primes b j) (h3 j) (hband j).1 (hband j).2 _ v).2)

theorem valid (A : BandInputs) (b : Blk) (i : Fin 310) (hs : blockSite b = .inr i) :
    ∀ hne hW hp, ValidInputs (upperBlockFieldLaws (primes b) hne)
      (block_upperDatumHyp (primes b) hW hp hne) (BlockSpecPaper.blockScale b)
      (record i).ordinary (record i).reserved (record i).realCap := by
  intro hne hW hp
  let H := block_upperDatumHyp (primes b) hW hp hne
  have h3 : ∀ j, primes b j % 4 = 3 := fun j => (blockPrimes_mod_ge b j).1
  have hband := blockPrimes_mem_band hs
  have hbud := (PaperNumbers.paperCell_budget b).2 i hs
  have hb := blockLeast_le b
  have hex := blockLeast_mem b
  obtain ⟨w20, w10, caps⟩ := bandRows A i _ (primes b) (blockLeast b)
    (blockPrimes_injective b) h3 hband hbud hb hex hne hW hp
  rw [reserved_eq]
  have h10 (f : FieldTy) := upper_root10_of_cert (primes b) (blockLeast b) f
    (reserved_prime A i f) h3 hband hbud hb hex hne (H.one0 f)
  refine ⟨fun f => root20 A b i hs hne f (H.two0 f), fun f => ?_, h10, fun f => ?_,
    fun f => ?_, fun f => ?_, w10, fun f => ?_, fun t φ => ?_⟩
  · rw [rowD1_eq_rowD0_two (primes b) hne f (H.two1 f) (H.two0 f)]
    exact root20 A b i hs hne f _
  · rw [rowD1_eq_rowD0_one (primes b) hne f (H.one1 f) (H.one0 f)]
    exact h10 f
  · rw [(ordinary_rows i f).1, (ordinary_rows i f).2.1, (ordinary_rows i f).2.2]
    exact w20 f
  · rw [rowD1_eq_rowD0_two (primes b) hne f (H.two1 f) (H.two0 f),
      (ordinary_rows i f).1, (ordinary_rows i f).2.1, (ordinary_rows i f).2.2]
    exact w20 f
  · rw [rowD1_eq_rowD0_one (primes b) hne f (H.one1 f) (H.one0 f)]
    exact w10 f
  · by_cases ht : t = (.L, .L)
    · subst t
      rw [cap_LL]
      exact upperStateLayerCap_of_band i (primes b) (blockLeast b) h3 hband hbud hb hex hne
        (.L,.L) _ (A.layerLL i) φ
    · rw [cap_other i t.1 t.2 ht]
      exact caps t φ

/-- The upper-block constructor for the law used by the comparison prices. -/
noncomputable def block (A : BandInputs) (b : Blk) (i : Fin 310) (hs : blockSite b = .inr i) :
    UpperBlockInputs (paperBlockOf PaperNumbers.paperCell) b where
  hp j := (UpperRecords.band_start_min i).trans (upper_hp hs j)
  W := weights i
  r := BlockSpecPaper.blockScale b
  hr := blockScale_pos b
  ord := (record i).ordinary
  res := (record i).reserved
  k := (record i).realCap
  hWOK := weights_ok i
  hV := valid A b i hs

end Sarkozy.RecordInduction.UpperScale
