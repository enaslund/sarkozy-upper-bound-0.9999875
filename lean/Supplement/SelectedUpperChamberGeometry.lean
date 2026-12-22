module

public import Supplement.SelectedUpperFENonstar
public import Sarkozy.UpperCapsPaper.Caps
public import Sarkozy.BlockInputs.UpperLayer
public import Sarkozy.PartVLaws.SmallCuts
public import Sarkozy.SpectralD.CollisionOperators
public import Sarkozy.SpectralD.SmallNonstarOperator

/-! The shared nine-site type of the one-layer chamber cuts EL11 and FL11,
with the degree and occupancy estimates for both physical graphs. -/

@[expose] public section

namespace Sarkozy.RecordInduction.UpperPrime.Chamber

open Finset Sarkozy.Labellings Sarkozy.Extraction Sarkozy.ExtractionK Sarkozy.SpectralD
  Sarkozy.PartVLaws.FieldGraphs Sarkozy.SecondOrder

inductive Kind | el | fl deriving DecidableEq
abbrev Vertex := ZMod 6 × Fin 3 × Unit
abbrev baseCut := (chamberCut 0).prodLeft (Fin 3 × Unit)
abbrev Site := baseCut.Half

def graph : Kind → OrientedGraph Vertex
  | .el => chamberGraph .E Unit
  | .fl => chamberGraph .F Unit

noncomputable abbrev data (c : Kind) : Cuts.SpecData Vertex where
  G := graph c
  cut := baseCut
  aut u v := by cases c <;> first | exact (chamberData .E Unit).aut u v | exact (chamberData .F Unit).aut u v
  order := (chamberData .E Unit).order

theorem el_data : data .el = chamberData .E Unit := rfl
theorem fl_data : data .fl = chamberData .F Unit := rfl

def edge : Kind → Vertex → Vertex → Bool
  | .el => twoLayerEdge typeL typeE
  | .fl => twoLayerEdge typeL typeF

theorem mem_edge (c : Kind) (u v : Vertex) : (u,v) ∈ (data c).G.E ↔ edge c u v = true := by
  cases c <;> first | exact mem_chamberGraph .E Unit u v | exact mem_chamberGraph .F Unit u v

abbrev cutCap : Kind → UpperCapsPaper.Cap | .el => .EL11 | .fl => .FL11

variable (c : Kind)


theorem half_card : Fintype.card Site = 9 := by decide +kernel

theorem half_card_data : Fintype.card (data c).cut.Half = 9 := half_card

theorem cross_count : (data c).crossPairs.card = 24 := by
  rw [crossPairs_eq_edgeCrossPairs (data c) (edge c) (mem_edge c)]
  cases c <;> decide +kernel

theorem cross_degree (i : Site) : ((data c).Nset i).card ≤ 4 := by
  rw [Nset_eq_edgeNeighbours (data c) (edge c) (mem_edge c)]
  revert i
  cases c <;> decide +kernel

theorem half_degree (i : (data c).cut.Half) : rowsDeg0 (data c).halfGraph i ≤ 3 := by
  have h : ∀ i : (data c).cut.Half, (univ.filter fun j : (data c).cut.Half =>
      edge c i.1 j.1 = true ∨ edge c j.1 i.1 = true).card ≤ 3 := by
    cases c <;> decide +kernel
  rw [rowsDeg0_eq_full_nbrCount, nbrCount_erase_self]
  unfold graphNbrs
  convert h i using 2
  ext j
  simp only [mem_filter, mem_univ, true_and]
  exact or_comm.trans (or_congr (((data c).mem_halfGraph _).trans (mem_edge c _ _)) (((data c).mem_halfGraph _).trans (mem_edge c _ _)))

theorem full_degree (i : (data c).cut.Half) : cmpDeg (data c).halfGraph (data c).sgn i ≤ 7 :=
  Nat.add_le_add (half_degree c i) (cross_degree c i)

theorem count_error {p : ℕ} (hp : 2 ^ 46 ≤ p) (i : (data c).cut.Half) :
    coarseError (rowsDeg0 (data c).halfGraph i) p 9 ≤ 1 / 100000 := by
  refine (coarseError_mono (by norm_num) (half_degree c i)).trans ?_
  rw [coarseError_eq]
  norm_num only [Nat.cast_ofNat, Nat.reducePow]
  have hr := FE.rate hp
  have hr2 := pow_le_pow_left₀ (inv_nonneg.mpr (Real.sqrt_nonneg p)) hr 2
  norm_num at hr hr2 ⊢
  linarith

theorem jsp : cmpJsp (data c).halfGraph (data c).sgn ≤ 663552 := by
  have hdeg (i j : (data c).cut.Half) : rowsCU (data c).halfGraph (data c).sgn i j ≤ 3 :=
    (card_filter_le _ _).trans (half_degree c i)
  have hb (i j : (data c).cut.Half) : cmpDeg (data c).halfGraph (data c).sgn i + rowsCU (data c).halfGraph (data c).sgn i j +
      rowsCU (data c).halfGraph (data c).sgn j i ≤ 13 := by
    have := full_degree c i
    have := hdeg i j
    have := hdeg j i
    omega
  calc _ ≤ ∑ _i : (data c).cut.Half, ∑ _j : (data c).cut.Half, (2 : ℝ)^13 :=
          sum_le_sum fun i _ => sum_le_sum fun j _ => pow_le_pow_right₀ (by norm_num) (hb i j)
    _ = _ := by
          simp only [sum_const, card_univ, nsmul_eq_mul]
          change (Fintype.card (data c).cut.Half : ℝ) * ((Fintype.card (data c).cut.Half : ℝ) * 2^13) = _
          rw [half_card_data c]
          norm_num

theorem lambda {p : ℕ} (hp : 2^46 ≤ p) : cmpLambda0 (data c).halfGraph (data c).sgn p 9 (1/1000) 2 ≤ 103/100 := by
  have he := count_error c hp
  have hR : rowsR (data c).halfGraph p 9 univ ≤ (100001/99999 : ℝ)^9 := by
    calc _ ≤ ∏ _i : (data c).cut.Half, (100001/99999 : ℝ) := by
          apply prod_le_prod₀
          · intro i _
            norm_num only [Nat.cast_ofNat]
            exact div_nonneg (by linarith [coarseError_nonneg (q := (p:ℝ)) (by norm_num : (0:ℝ) ≤ 9) (rowsDeg0 (data c).halfGraph i)]) (by linarith [he i])
          · intro i _
            norm_num only [Nat.cast_ofNat]
            apply (div_le_iff₀ (by linarith [he i])).mpr
            linarith [he i]
      _ = _ := by rw [prod_const,card_univ,half_card_data c]
  have hP : (99999/100000 : ℝ)^9 ≤ ∏ i : (data c).cut.Half, (1-coarseError (rowsDeg0 (data c).halfGraph i) p 9) := by
    calc _ = ∏ _i : (data c).cut.Half, (99999/100000 : ℝ) := by rw [prod_const,card_univ,half_card_data c]
         _ ≤ _ := prod_le_prod₀ (fun _ _ => by norm_num) (fun i _ => by linarith [he i])
  have hr := pow_le_pow_left₀ (inv_nonneg.mpr (Real.sqrt_nonneg p)) (FE.rate hp) 2
  have hJ := mul_le_mul_of_nonneg_left (jsp c) (sq_nonneg ((Real.sqrt (p:ℝ))⁻¹))
  have hE := FE.exp_small (x := (Real.sqrt (p:ℝ))⁻¹^2 * cmpJsp (data c).halfGraph (data c).sgn) (by linarith)
  have hR0 := rowsR_univ_ge_one (q:=(p:ℝ)) (n:=9) (data c).halfGraph (fun i => (he i).trans_lt (by norm_num))
  have hnum := mul_le_mul (pow_le_pow_left₀ (zero_le_one.trans hR0) hR 2) hE
    (Real.exp_pos _).le (sq_nonneg _)
  have hden := mul_le_mul_of_nonneg_left hP (sq_nonneg (1-(1/1000:ℝ)))
  unfold cmpLambda0
  norm_num only [Nat.cast_ofNat] at hden ⊢
  apply (div_le_iff₀ (lt_of_lt_of_le (by norm_num) hden)).mpr
  norm_num at hnum hden ⊢
  linarith


end Sarkozy.RecordInduction.UpperPrime.Chamber
