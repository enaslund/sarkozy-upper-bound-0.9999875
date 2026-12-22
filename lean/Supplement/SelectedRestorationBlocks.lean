module

public import Supplement.SelectedRestorationCensusCaps
public import Supplement.SelectedRestorationRegime

/-! The assigned log cap bounds every individual physical greedy block in
its piece. A positive contribution of its first prime forces its bucket to
occur in the histogram. The geometric bound holds for every block cut from
a cell with the certified cardinality. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Restoration.Census

open Finset Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.PaperNumbers Sarkozy.Misc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bucket_caps : ∀ i : Fin 33, ∀ k ∈ partsIn i, ∀ e ∈ histN k,
    (e.1:ℚ)*570/65536 ≤ (data i).logCap := by decide +kernel

private theorem occupied {k b : ℕ} (h : 0 < histAt k 2 b) : ∃ e ∈ histN k, e.1 = b := by
  by_contra! hn
  have z : ∀ xs : List (ℕ × ℕ × ℕ), (∀ e ∈ xs, e.1 ≠ b) →
      (xs.map fun e => if e.1=b then wsel 2 e else 0).sum=0 := by
    intro xs
    induction xs with
    | nil => simp
    | cons e es ih =>
      intro n
      simp only [List.map_cons,List.sum_cons,ite_eq_right (n e List.mem_cons_self),zero_add]
      exact ih fun y hy => n y (List.mem_cons_of_mem e hy)
  exact (Nat.ne_of_gt h) (z (histN k) hn)

theorem greedy_block_cap (H : HistogramClaim) (i : Fin 33) {k : ℕ} (hk : k ∈ partsOf i)
    {B : List ℕ} (hB : B ∈ greedyOf k) : Real.log (B.prod:ℝ) ≤ ((data i).logCap:ℝ) := by
  have inPiece : k ∈ partsIn i := (List.mem_filter.mp hk).1
  have klt : k < 35 := List.mem_range.mp (List.mem_filter.mp inPiece).1
  have part : partList k ∈ (paperPiece i).parts := List.mem_map.mpr ⟨k,hk,rfl⟩
  obtain ⟨ps,pos,units,logs⟩ := paperPiece_partsOK i _ part
  have sub (p : ℕ) (hp : p ∈ B) : p ∈ partList k := by
    rw [←greedyBlocks_flatten binU integerBudget (partList k)]
    exact List.mem_flatten.mpr ⟨B,hB,hp⟩
  have ne := greedyBlocks_ne_nil binU integerBudget binU_le ps B hB
  obtain ⟨p,bs,rfl⟩ := List.exists_cons_of_ne_nil ne
  let b := blockBin binU (p::bs)
  have ub : 0 < blockU binU (p::bs) := by
    have := units p (sub p List.mem_cons_self)
    simp only [blockU,List.map_cons,List.sum_cons]
    omega
  have hb := bin_bounds ub (greedyBlocks_budget binU integerBudget binU_le (partList k) _ hB)
  have hp := pos p (sub p List.mem_cons_self)
  have weight : 0 < wd 2 p := by
    change 0 < ⌈(2:ℝ)^95/p⌉₊
    exact Nat.ceil_pos.mpr (div_pos (by norm_num) (by exact_mod_cast hp))
  have member : wd 2 p ∈ (((greedyOf k).filter fun B => blockBin binU B = b).map
      fun B => wd 2 (B.headD 0)) := List.mem_map.mpr ⟨p::bs,List.mem_filter.mpr ⟨hB,by simp [b]⟩,rfl⟩
  have paid := H k klt 2 (Or.inl rfl) b (Finset.mem_Icc.mpr hb)
  obtain ⟨e,he,eb⟩ := occupied (weight.trans_le ((List.le_sum_of_mem member).trans paid))
  have row := (Rat.cast_le (K:=ℝ)).mpr (bucket_caps i k inPiece e he)
  push_cast at row
  rw [eb] at row
  rw [log_prod_eq _ (fun q hq => pos q (sub q hq))]
  apply (exactBlock_log_le_bin binU _ (fun q hq => logs q (sub q hq))).trans
  norm_num [b,PartV.middleBudget] at row ⊢
  exact row

/-- A sorted block of an actual geometric cell satisfies the same piece cap,
including the final block when it contains fewer than the nominal number of primes. -/
theorem geometric_block_cap (k : Fin 5) (j : Fin (original k).n) (m : ℕ) :
    let i := geoPiece k
    let x := cellPoint (cellStart i) (pieceStop i:ℝ) (original k).n
    let n := cellCard 570 (cellStart i) (pieceStop i:ℝ) (original k).n j
    Real.log ((cellBlock (cellList (x j) (x (j+1))) n m).prod:ℝ) ≤ ((data i).logCap:ℝ) := by
  let i := geoPiece k
  let x := cellPoint (cellStart i) (pieceStop i:ℝ) (original k).n
  let n := cellCard 570 (cellStart i) (pieceStop i:ℝ) (original k).n j
  let ps := cellList (x j) (x (j+1))
  have hX : XCh ≤ pieceStop i := by
    have h : ∀ r : Fin 5, XCh ≤ pieceStop (geoPiece r) := by decide +kernel
    exact h k
  have one : (1:ℝ) ≤ cellStart i := le_trans (by norm_num [XCh]) (le_max_right _ _ : (XCh:ℝ) ≤ cellStart i)
  have top : cellStart i ≤ pieceStop i := max_le (by exact_mod_cast (pieceStart_lt_pieceStop i).le) (by exact_mod_cast hX)
  have hn : 1 ≤ (original k).n := by have := j.isLt; omega
  have hx : 1 ≤ x (j+1) := one.trans (cellPoint_le_top (by linarith) top hn j.isLt).1
  have mem (p : ℕ) (hp : p ∈ ps) : 0 < p ∧ (p:ℝ) < x (j+1) := by
    have h := mem_cellPrimes.mp (mem_cellList.mp hp)
    exact ⟨h.1.pos,h.2.2.2⟩
  change Real.log ((cellBlock ps n m).prod:ℝ) ≤ ((data i).logCap:ℝ)
  rw [log_prod_eq (cellBlock ps n m) (fun p hp => (mem p (List.mem_of_mem_drop (List.mem_of_mem_take hp))).1)]
  exact (cellBlock_log_le ps n m hx mem).trans ((geometric_caps k).1 j j.isLt)

end Sarkozy.RecordInduction.Selected.Restoration.Census
