module

public import Supplement.SelectedRestorationBlocks
public import Supplement.SelectedRestorationMass
public import Supplement.SelectedRestorationMonotone

/-! Both inputs to the clipped margin on the physical selected blocks. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Restoration.Census

open Finset Sarkozy.PartV Sarkozy.PaperNumbers Sarkozy.Misc Sarkozy.BlockSpecPaper
  Sarkozy.PartVLaws Sarkozy.CancellationSteps Sarkozy.FirstStagePaper Sarkozy.MainTarget

private theorem pow_cap {q : ℕ} (i : Fin 33) {a : ℝ} (ha : 0 ≤ a)
    (hlog : Real.log (q:ℝ) ≤ ((data i).logCap:ℝ)) :
    (q:ℝ)^(2*a) ≤ assignedCap a i := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · by_cases h : a = 0
    · simp [h,assignedCap]
    · rw [Nat.cast_zero,Real.zero_rpow (by positivity : 2*a ≠ 0)]
      exact (Real.exp_pos _).le
  · rw [Real.rpow_def_of_pos (by exact_mod_cast hq),assignedCap]
    apply Real.exp_le_exp.mpr
    rw [mul_comm (Real.log _)]
    exact mul_le_mul_of_nonneg_left hlog (by linarith)

private theorem geo_of_cell {i : Fin 33} {j : ℕ} (hj : j < cellNum i) :
    ∃ k : Fin 5, geoPiece k = i := by
  have h : 28 ≤ i.val := by
    by_contra! hi
    have top := pieceStop_le_XCh i hi
    simp only [cellNum,not_lt.mpr top,↓reduceIte] at hj
    omega
  exact ⟨⟨i.val-28,by omega⟩,Fin.ext (by dsimp [geoPiece]; omega)⟩

private theorem descriptor_bound (H : HistogramClaim) (i : Fin 33) {a : ℝ} (ha : 0 ≤ a)
    {c : ℕ} (hc : c ∈ exDesc i ∪ cellDesc i) : descTerm i a 0 c ≤ assignedCap a i := by
  rcases mem_union.mp hc with he | hc
  · obtain ⟨⟨k,m⟩,hm,rfl⟩ := mem_image.mp he
    obtain ⟨hk,hm⟩ := mem_sigma.mp hm
    have hlen := mem_range.mp hm
    have member : (greedyOf k).getD m [] ∈ greedyOf k := by
      rw [List.getD_eq_getElem _ _ hlen]
      exact List.getElem_mem ..
    simpa [descTerm,exTerm,exactTerm] using pow_cap i ha (greedy_block_cap H i (List.mem_toFinset.mp hk) member)
  · obtain ⟨⟨j,m⟩,hm,rfl⟩ := mem_image.mp hc
    have hj := mem_range.mp (mem_sigma.mp hm).1
    obtain ⟨k,rfl⟩ := geo_of_cell hj
    have e : cellCount (cellStart (geoPiece k)) (pieceStop (geoPiece k)) = (original k).n := by
      have hX : ∀ l : Fin 5, XCh < pieceStop (geoPiece l) := by decide +kernel
      simpa only [cellNum,ite_eq_left (hX k)] using recorded_cells k
    have jlt : j < (original k).n := hj.trans_eq (recorded_cells k)
    have cap := pow_cap (geoPiece k) ha (geometric_block_cap k ⟨j,jlt⟩ m)
    simpa [descTerm,cellTerm,cellPs,paperPiece,blockProd,e,PartV.middleBudget] using cap

/-- Each physical block lies below its assigned exponential cap, even when
its active prime coordinates form only a subset of a listed block. -/
theorem selected_block_price (H : HistogramClaim) (i : Fin 33) {a : ℝ} (ha : 0 ≤ a)
    {U : Fin 310 → CellRule} (b : PaperBlock (paperCellWith U)) (hs : blockSite b = .inl i) :
    paperSelAt (paperAtomMap (paperBlockOf (paperCellWith U))) a (.inr b) ≤ assignedCap a i := by
  obtain ⟨hc,hp⟩ := block_desc i ha 0 b hs
  exact (show _ ≤ descTerm i a 0 b.val.2 by simpa only [pow_zero,one_mul] using hp).trans
    (descriptor_bound H i ha hc)

/-- The radius inequality for the physical least prime follows from its site. -/
theorem selected_block_mass {U : Fin 310 → CellRule} (i : Fin 33)
    (b : PaperBlock (paperCellWith U)) (hs : blockSite b = .inl i) :
    midPoly (MiddleRecords.pieceWeights i) (1/Real.sqrt (blockLeast b)) ≤ assignedMass i := by
  have h := siteStart_le_blockLeast b
  rw [hs] at h
  exact physical_mass_le i h

/-- On a selection of actual middle blocks, the value booked with assigned
piece ceilings underestimates the variance lemma's restoration. The selection
uses its actual prime coordinates and the mass uses each block's least prime.
The statement includes the empty selection and any repeated piece indices. -/
theorem selected_word_gain (H : HistogramClaim) {a : ℝ} (ha : 0 ≤ a) {U : Fin 310 → CellRule}
    (S : Finset (PaperBlock (paperCellWith U))) (i : PaperBlock (paperCellWith U) → Fin 33)
    (hs : ∀ b ∈ S, blockSite b = .inl (i b)) {M N χ X : ℝ}
    (hM : 1 ≤ M) (hMN : M ≤ N) (hχ : 0 ≤ χ) (hχX : χ ≤ X) :
    gain (∏ b ∈ S, assignedCap a (i b)) ((∏ b ∈ S, assignedMass (i b))-1) N X ≤
      Variance.restorationF
        (∏ b ∈ S, paperSelAt (paperAtomMap (paperBlockOf (paperCellWith U))) a (.inr b))
        ((∏ b ∈ S, midPoly (MiddleRecords.pieceWeights (i b)) (1/Real.sqrt (blockLeast b)))-1) M χ := by
  let sel (b : PaperBlock (paperCellWith U)) :=
    paperSelAt (paperAtomMap (paperBlockOf (paperCellWith U))) a (.inr b)
  let mass (b : PaperBlock (paperCellWith U)) :=
    midPoly (MiddleRecords.pieceWeights (i b)) (1/Real.sqrt (blockLeast b))
  have s1 (b) : 1 ≤ sel b := one_le_paperSelAt _ ha _
  have m1 (b) : 1 ≤ mass b := one_le_midPoly _ (by positivity)
  have cap : 1 ≤ ∏ b ∈ S, sel b := one_le_prod₀ fun b _ => s1 b
  have hm : 1 ≤ ∏ b ∈ S, mass b := one_le_prod₀ fun b _ => m1 b
  rw [← gain_eq_restorationF (zero_le_one.trans cap) hM hχ]
  exact gain_antitone cap (prod_le_prod₀ (fun b _ => zero_le_one.trans (s1 b))
      (fun b hb => selected_block_price H (i b) ha b (hs b hb))) (sub_nonneg.mpr hm)
    (sub_le_sub_right (prod_le_prod₀ (fun b _ => zero_le_one.trans (m1 b))
      (fun b hb => selected_block_mass (i b) b (hs b hb))) 1) hM hMN hχ hχX

end Sarkozy.RecordInduction.Selected.Restoration.Census
