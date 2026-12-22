module

public import Supplement.SelectedUpperFENonstar
public import Supplement.SelectedUpperRectangleCount
public import Supplement.SelectedUpperRestrictedClasses
public import Sarkozy.BlockInputs.UpperLayer
public import Sarkozy.PartVLaws.SmallCuts
public import Sarkozy.SpectralD.CollisionOperators
public import Sarkozy.SpectralD.SmallNonstarOperator

/-! Geometry of the actual FL22 layer cut and the numerical
bounds used for compressed extraction on its eighteen-site half. -/

@[expose] public section

namespace Sarkozy.RecordInduction.UpperPrime.FL

open Finset Sarkozy.Labellings Sarkozy.Extraction Sarkozy.ExtractionK Sarkozy.SpectralD
  Sarkozy.PartVLaws.FieldGraphs Sarkozy.SecondOrder

noncomputable abbrev D := Sarkozy.BlockInputs.upFieldLayer .F .L

theorem mem_edge (u v : Fin 3 × ZMod 6 × Fin 2) :
    (u, v) ∈ D.G.E ↔ twoLayerEdge typeF typeL u v = true :=
  mem_twoLayerGraph _ _ PartV.FType.F.rel_proper PartV.FType.L.rel_proper (u,v)

theorem half_card : Fintype.card D.cut.Half = 18 := by decide +kernel

theorem cross_count : D.crossPairs.card = 84 := by
  rw [crossPairs_eq_edgeCrossPairs D (twoLayerEdge typeF typeL) mem_edge]
  decide +kernel

theorem cross_degree (i : D.cut.Half) : (D.Nset i).card ≤ 5 := by
  rw [Nset_eq_edgeNeighbours D (twoLayerEdge typeF typeL) mem_edge]
  revert i
  decide +kernel

theorem half_degree (i : D.cut.Half) : rowsDeg0 D.halfGraph i ≤ 5 := by
  have h : ∀ i : D.cut.Half, (univ.filter fun j : D.cut.Half =>
      twoLayerEdge typeF typeL i.1 j.1 = true ∨ twoLayerEdge typeF typeL j.1 i.1 = true).card ≤ 5 := by
    decide +kernel
  rw [rowsDeg0_eq_full_nbrCount, nbrCount_erase_self]
  unfold graphNbrs
  simp only [Cuts.SpecData.mem_halfGraph]
  convert h i using 2
  ext j
  simp only [mem_filter, mem_univ, true_and]
  exact or_comm.trans (or_congr (mem_edge _ _) (mem_edge _ _))

def heavy (v : D.cut.Half) : Bool := decide (v.val.1.val ≠ 1)

def budget (v : D.cut.Half) : ℕ := if heavy v then 9 else 7

theorem varied_degree (i : D.cut.Half) : cmpDeg D.halfGraph D.sgn i ≤ budget i+1 := by
  change rowsDeg0 D.halfGraph i + (D.Nset i).card ≤ budget i+1
  rw [Nset_eq_edgeNeighbours D (twoLayerEdge typeF typeL) mem_edge]
  have h : rowsDeg0 D.halfGraph i = (univ.filter fun j : D.cut.Half =>
      twoLayerEdge typeF typeL i.val j.val ∨ twoLayerEdge typeF typeL j.val i.val).card := by
    rw [rowsDeg0_eq_full_nbrCount,nbrCount_erase_self]
    unfold graphNbrs
    congr 1
    ext j
    simp only [mem_filter,mem_univ,true_and]
    exact or_comm.trans (or_congr ((D.mem_halfGraph _).trans (mem_edge _ _)) ((D.mem_halfGraph _).trans (mem_edge _ _)))
  rw [h]
  clear h
  revert i
  decide +kernel

theorem full_degree (i : D.cut.Half) : cmpDeg D.halfGraph D.sgn i ≤ 10 := by
  apply (varied_degree i).trans
  unfold budget
  split <;> decide

theorem count_error {p : ℕ} (hp : 2 ^ 46 ≤ p) (i : D.cut.Half) :
    coarseError (rowsDeg0 D.halfGraph i) p 18 ≤ 1 / 10000 := by
  refine (coarseError_mono (by norm_num) (half_degree i)).trans ?_
  rw [coarseError_eq]
  norm_num only [Nat.cast_ofNat, Nat.reducePow]
  have hr := FE.rate hp
  have hr2 := pow_le_pow_left₀ (inv_nonneg.mpr (Real.sqrt_nonneg p)) hr 2
  norm_num at hr hr2 ⊢
  linarith

theorem jsp : cmpJsp D.halfGraph D.sgn ≤ 339738624 := by
  have hdeg (i j : D.cut.Half) : rowsCU D.halfGraph D.sgn i j ≤ 5 :=
    (card_filter_le _ _).trans (half_degree i)
  have hb (i j : D.cut.Half) : cmpDeg D.halfGraph D.sgn i + rowsCU D.halfGraph D.sgn i j +
      rowsCU D.halfGraph D.sgn j i ≤ 20 := by
    have := full_degree i
    have := hdeg i j
    have := hdeg j i
    omega
  calc _ ≤ ∑ _i : D.cut.Half, ∑ _j : D.cut.Half, (2 : ℝ)^20 :=
          sum_le_sum fun i _ => sum_le_sum fun j _ => pow_le_pow_right₀ (by norm_num) (hb i j)
    _ = _ := by
          simp only [sum_const, card_univ, nsmul_eq_mul]
          change (Fintype.card D.cut.Half : ℝ) * ((Fintype.card D.cut.Half : ℝ) * 2^20) = _
          rw [half_card]
          norm_num

theorem lambda {p : ℕ} (hp : 2^46 ≤ p) : cmpLambda0 D.halfGraph D.sgn p 18 (1/1000) 2 ≤ 103/100 := by
  have he := count_error hp
  have hR : rowsR D.halfGraph p 18 univ ≤ (10001/9999 : ℝ)^18 := by
    calc _ ≤ ∏ _i : D.cut.Half, (10001/9999 : ℝ) := by
          apply prod_le_prod₀
          · intro i _
            norm_num only [Nat.cast_ofNat]
            exact div_nonneg (by linarith [coarseError_nonneg (q := (p:ℝ)) (by norm_num : (0:ℝ) ≤ 18) (rowsDeg0 D.halfGraph i)]) (by linarith [he i])
          · intro i _
            norm_num only [Nat.cast_ofNat]
            apply (div_le_iff₀ (by linarith [he i])).mpr
            linarith [he i]
      _ = _ := by rw [prod_const,card_univ,half_card]
  have hP : (9999/10000 : ℝ)^18 ≤ ∏ i : D.cut.Half, (1-coarseError (rowsDeg0 D.halfGraph i) p 18) := by
    calc _ = ∏ _i : D.cut.Half, (9999/10000 : ℝ) := by rw [prod_const,card_univ,half_card]
         _ ≤ _ := prod_le_prod₀ (fun _ _ => by norm_num) (fun i _ => by linarith [he i])
  have hr := pow_le_pow_left₀ (inv_nonneg.mpr (Real.sqrt_nonneg p)) (FE.rate hp) 2
  have hJ := mul_le_mul_of_nonneg_left jsp (sq_nonneg ((Real.sqrt (p:ℝ))⁻¹))
  have hE := FE.exp_small (x := (Real.sqrt (p:ℝ))⁻¹^2 * cmpJsp D.halfGraph D.sgn) (by linarith)
  have hR0 := rowsR_univ_ge_one (q:=(p:ℝ)) (n:=18) D.halfGraph (fun i => (he i).trans_lt (by norm_num))
  have hnum := mul_le_mul (pow_le_pow_left₀ (zero_le_one.trans hR0) hR 2) hE
    (Real.exp_pos _).le (sq_nonneg _)
  have hden := mul_le_mul_of_nonneg_left hP (sq_nonneg (1-(1/1000:ℝ)))
  unfold cmpLambda0
  norm_num only [Nat.cast_ofNat] at hden ⊢
  apply (div_le_iff₀ (lt_of_lt_of_le (by norm_num) hden)).mpr
  norm_num at hnum hden ⊢
  linarith


abbrev Site := D.cut.Half
def siteRank (u : Site) := 6*u.val.1.val+u.val.2.1.val
def rank (e : Site × Site) := 18*siteRank e.2 + siteRank e.1

theorem rank_injective : Function.Injective rank := by
  change ∀ e f : Site × Site, rank e = rank f → e = f
  decide +kernel

noncomputable def E : Finset (Site × Site) := edgeCrossPairs (twoLayerEdge typeF typeL) D.cut
theorem cross_eq : D.crossPairs = E := crossPairs_eq_edgeCrossPairs D _ mem_edge

theorem cross_tally : (∀ v : Site, (E.filter (fun e => e.1=v)).card = (D.Nset v).card) ∧
    (∀ v : Site, (E.filter (fun e => e.2=v)).card = (D.Nset v).card) := by
  rw [Nset_eq_edgeNeighbours D (twoLayerEdge typeF typeL) mem_edge]
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem class_count : (compressedPartition rank E).card ≤ 4374 :=
  (CompressedSize.card_le_ordered rank E rank_injective.injOn).trans (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem rectangle_count : ((compressedPartition rank E).filter (fun d => 4 ≤ d.1.card)).card ≤ 96 :=
  (CompressedSize.big_class_le rank E rank_injective.injOn).trans (by decide +kernel)

def heavyEdge (e : Site × Site) : Bool := heavy e.1 && heavy e.2

noncomputable def heavyEdges := E.filter fun e => heavyEdge e

set_option maxHeartbeats 4000000 in
theorem heavy_count : ((compressedPartition rank E).filter (fun d => d.1 ⊆ heavyEdges)).card ≤ 714 :=
  (CompressedSize.card_restricted rank E heavyEdges rank_injective.injOn).trans (by decide +kernel)

end Sarkozy.RecordInduction.UpperPrime.FL
