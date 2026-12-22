module

public import Sarkozy.BlockInputs.UpperLayer
public import Sarkozy.PartVLaws.SmallCuts
public import Sarkozy.SpectralD.CollisionOperators
public import Sarkozy.SpectralD.SmallNonstarOperator

/-! Geometry of the actual FE22 upper-layer cut and the numerical
bounds used for two-edge singleton extraction on its nine-site half. -/

@[expose] public section

namespace Sarkozy.RecordInduction.UpperPrime.FE

open Finset Sarkozy.Labellings Sarkozy.Extraction Sarkozy.ExtractionK Sarkozy.SpectralD
  Sarkozy.PartVLaws.FieldGraphs Sarkozy.SecondOrder

noncomputable abbrev D := Sarkozy.BlockInputs.upFieldLayer .F .E

private theorem mem_edge (u v : Fin 3 × Fin 3 × Fin 2) :
    (u, v) ∈ D.G.E ↔ twoLayerEdge typeF typeE u v = true :=
  mem_twoLayerGraph _ _ PartV.FType.F.rel_proper PartV.FType.E.rel_proper (u,v)

theorem half_card : Fintype.card D.cut.Half = 9 := by decide +kernel

theorem cross_count : D.crossPairs.card = 12 := by
  rw [crossPairs_eq_edgeCrossPairs D (twoLayerEdge typeF typeE) mem_edge]
  decide +kernel

theorem cross_degree (i : D.cut.Half) : (D.Nset i).card ≤ 2 := by
  rw [Nset_eq_edgeNeighbours D (twoLayerEdge typeF typeE) mem_edge]
  revert i
  decide +kernel

theorem half_degree (i : D.cut.Half) : rowsDeg0 D.halfGraph i ≤ 2 := by
  have h : ∀ i : D.cut.Half, (univ.filter fun j : D.cut.Half =>
      twoLayerEdge typeF typeE i.1 j.1 = true ∨ twoLayerEdge typeF typeE j.1 i.1 = true).card ≤ 2 := by
    decide +kernel
  rw [rowsDeg0_eq_full_nbrCount, nbrCount_erase_self]
  unfold graphNbrs
  simp only [Cuts.SpecData.mem_halfGraph]
  convert h i using 2
  ext j
  simp only [mem_filter, mem_univ, true_and]
  exact or_comm.trans (or_congr (mem_edge _ _) (mem_edge _ _))

theorem full_degree (i : D.cut.Half) : cmpDeg D.halfGraph D.sgn i ≤ 4 :=
  Nat.add_le_add (half_degree i) (cross_degree i)

theorem rate {p : ℕ} (hp : 2 ^ 46 ≤ p) : (Real.sqrt p)⁻¹ ≤ 1 / 8388608 := by
  have hp' : (8388608 : ℝ) ^ 2 ≤ p := by
    exact_mod_cast (show 8388608 ^ 2 ≤ p by norm_num at hp ⊢; exact hp)
  rw [inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) ((Real.le_sqrt (by norm_num) (by positivity)).mpr hp')

theorem count_error {p : ℕ} (hp : 2 ^ 46 ≤ p) (i : D.cut.Half) :
    coarseError (rowsDeg0 D.halfGraph i) p 9 ≤ 1 / 1000 := by
  refine (coarseError_mono (by norm_num) (half_degree i)).trans ?_
  rw [coarseError_eq]
  norm_num only [Nat.cast_ofNat, Nat.reducePow]
  have hr := rate hp
  have hr2 := pow_le_pow_left₀ (inv_nonneg.mpr (Real.sqrt_nonneg p)) hr 2
  norm_num at hr hr2 ⊢
  linarith

theorem jsp : cmpJsp D.halfGraph D.sgn ≤ 20736 := by
  have hdeg (i j : D.cut.Half) : rowsCU D.halfGraph D.sgn i j ≤ 2 :=
    (card_filter_le _ _).trans (half_degree i)
  have hb (i j : D.cut.Half) : cmpDeg D.halfGraph D.sgn i + rowsCU D.halfGraph D.sgn i j +
      rowsCU D.halfGraph D.sgn j i ≤ 8 := by
    have := full_degree i
    have := hdeg i j
    have := hdeg j i
    omega
  calc _ ≤ ∑ _i : D.cut.Half, ∑ _j : D.cut.Half, (2 : ℝ)^8 :=
          sum_le_sum fun i _ => sum_le_sum fun j _ => pow_le_pow_right₀ (by norm_num) (hb i j)
    _ = _ := by
          simp only [sum_const, card_univ, nsmul_eq_mul]
          change (Fintype.card D.cut.Half : ℝ) * ((Fintype.card D.cut.Half : ℝ) * 2^8) = _
          rw [half_card]
          norm_num

private theorem degree_two_av {n : ℕ} (hn : n ≤ 2) : av n ≤ 3 := by
  interval_cases n <;> norm_num [av]

theorem occupancy (V W : Finset D.cut.Half) :
    cmpOc D.halfGraph ∅ V W (univ \ V) (univ \ W) ≤ 54 := by
  have hsum (C : Finset D.cut.Half) : ∑ i ∈ C, av (nbrCount D.halfGraph C i) ≤ 27 := by
    have hs : C.card ≤ 9 := (card_le_univ C).trans_eq half_card
    calc _ ≤ ∑ _i ∈ C, (3 : ℝ) := sum_le_sum fun i _ =>
            degree_two_av ((coverRow_nbrCount_le _ _ _).trans (half_degree i))
      _ = C.card * 3 := by simp
      _ ≤ 27 := by exact_mod_cast (show C.card * 3 ≤ 27 by omega)
  unfold cmpOc cmpHx cmpHz
  simp only [union_sdiff_of_subset (subset_univ V), union_sdiff_of_subset (subset_univ W),
    sdiff_self, notMem_empty, filter_false, card_empty, pow_zero, one_mul, bot_eq_empty,
    sum_empty, add_zero]
  exact (add_le_add (hsum _) (hsum _)).trans (by norm_num)

private theorem exposed_edges (V C : Finset D.cut.Half) (hVC : ∀ v ∈ V, v ∉ C) :
    edgesIn D.halfGraph V + edgesBetween D.halfGraph V C ≤ V.card * 2 := by
  obtain ⟨ord, hi, h0, _, h2, _⟩ := cmp_exists_order D.halfGraph V C hVC (fun _ => 0)
  rw [← cmp_sum_ordT D.halfGraph V C ord hi hVC (fun a ha v hv => h0 a ha v (hVC v hv)) h2]
  calc _ ≤ ∑ _v ∈ V, 2 := sum_le_sum fun v _ => (ordT_le_deg _ ord v).trans (half_degree v)
    _ = _ := by simp

theorem exposure {S : Finset (D.cut.Half × D.cut.Half)} {w : Fin 2 → D.cut.Half × D.cut.Half}
    (hw : IsWitness S S ∅ w) :
    cmpEx D.halfGraph ∅ (witV w) (witW w) (univ \ witV w) (univ \ witW w) ≤ 8 := by
  have hV := exposed_edges (witV w) (univ \ witV w) (fun v hv h => (mem_sdiff.mp h).2 hv)
  have hW := exposed_edges (witW w) (univ \ witW w) (fun v hv h => (mem_sdiff.mp h).2 hv)
  rw [witness_card_fst hw] at hV
  rw [witness_card_snd hw] at hW
  simpa only [cmpEx, filter_empty, card_empty, zero_add] using add_le_add hV hW

end Sarkozy.RecordInduction.UpperPrime.FE
