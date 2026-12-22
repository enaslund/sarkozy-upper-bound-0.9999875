module

public import Supplement.SelectedUpperRootSparseFrame
public import Supplement.SelectedUpperDoubleChamberFrame
public import Supplement.LowBandGeometry

/-! Distinct cross-edge neighbourhoods of the thirty-six physical half-sites.
The two copies of each LL20 chamber neighbourhood require only one list of
nonsingleton supports. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.RootFrame

open Finset Sarkozy.Labellings Sarkozy.SpectralD Sarkozy.SpectralD.Root Sarkozy.Extraction Sarkozy.ExtractionK
  Sarkozy.SecondOrder

inductive Cut | chamber | layer deriving DecidableEq

noncomputable def physical : Cut → Cuts.SpecData Slot
  | .chamber => SpectralD.Root.LL20 | .layer => SpectralD.Root.LL22

abbrev Site (k : Cut) := (physical k).cut.Half
def table : Cut → Fin 36 → Fin 36 → ℤ | .chamber => LL20.d | .layer => LL22.d
def code (k : Cut) : Site k ≃ Fin 36 := match k with | .chamber => LL20_chart | .layer => LL22_chart
def reps : Cut → Finset (Fin 36) | .chamber => univ.filter (fun i => i.val%2=0) | .layer => univ
def rawPrice : Cut → ℚ | .chamber => 941/10 | .layer => 347/10

variable (k : Cut)

theorem raw_nonneg : 0 ≤ rawPrice k := by cases k <;> decide +kernel

theorem code_sign (i j : Site k) : (physical k).sgn i j = table k (code k i) (code k j) := by
  cases k with | chamber => exact LL20_physical_sign i j | layer => exact LL22_physical_sign i j

theorem nsites : Fintype.card (Site k) = 36 := (Fintype.card_congr (code k)).trans (Fintype.card_fin _)
noncomputable abbrev pairs := retained (physical k).sgn
abbrev Index := Site k ⊕ (pairs k)

theorem tab_neighbours (i : Site k) :
    ((physical k).Nset i).map (code k).toEmbedding = neighbourhood (table k) (code k i) := by
  ext j
  simp only [mem_map,Equiv.coe_toEmbedding,Cuts.SpecData.Nset,mem_filter,mem_univ,true_and,neighbourhood]
  constructor
  · rintro ⟨u,hu,rfl⟩
    simpa only [code_sign] using hu
  · intro h
    exact ⟨(code k).symm j,by simpa only [code_sign,Equiv.apply_symm_apply] using h,(code k).apply_symm_apply j⟩

private theorem reps_cover : ∀ j : Fin 36, ∃ u ∈ reps k, neighbourhood (table k) j=neighbourhood (table k) u := by
  cases k <;> decide +kernel

private theorem power_sum : ∑ i ∈ reps k, 2^(neighbourhood (table k) i).card ≤ 36864 := by
  cases k <;> decide +kernel

theorem pair_count : (pairs k).card ≤ 36864 := by
  let N := (physical k).Nset
  have he : Finset.univ.biUnion (fun i : Site k => (N i).powerset) ⊆
      (reps k).biUnion (fun i => (N ((code k).symm i)).powerset) := by
    intro S hS
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hS
    obtain ⟨j,hj,hN⟩ := reps_cover k (code k i)
    have hn : N i=N ((code k).symm j) := by
      apply (map_injective (code k).toEmbedding)
      rw [tab_neighbours,tab_neighbours,Equiv.apply_symm_apply]
      exact hN
    exact mem_biUnion.mpr ⟨j,hj,hn ▸ hi⟩
  apply (card_filter_le ..).trans ((card_le_card he).trans ((card_biUnion_le ..).trans ?_))
  simp only [card_powerset]
  have hc (i : Fin 36) : (N ((code k).symm i)).card=(neighbourhood (table k) i).card := by
    calc _ = ((N ((code k).symm i)).map (code k).toEmbedding).card := (card_map ..).symm
         _ = _ := by rw [tab_neighbours,Equiv.apply_symm_apply]
  simp_rw [hc]
  exact power_sum k

theorem nindex : Fintype.card (Index k) ≤ 36900 := by
  rw [Fintype.card_sum,nsites,Fintype.card_coe]
  have h := pair_count k
  omega

theorem degree (j : Site k) : ((physical k).Nset j).card ≤ 12 := by
  cases k with | chamber => exact LL20_r_le j | layer => exact (LL22_r_le j).trans (by decide)

theorem internal_degree (j : Site k) : rowsDeg0 (physical k).halfGraph j ≤ 10 := by
  rw [rowsDeg0_eq_full_nbrCount]
  cases k with | chamber => exact LL20_d0_le j | layer => exact LL22_d0_le j

theorem pair_size (S : pairs k) : 2 ≤ S.val.card ∧ S.val.card ≤ 12 := by
  obtain ⟨hs,hc⟩ := mem_filter.mp S.2
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hs
  exact ⟨hc,(card_le_card (mem_powerset.mp hi)).trans (degree k i)⟩

theorem pair_nonempty (S : pairs k) : S.val.Nonempty := card_pos.mp ((by decide : 0 < 2).trans_le (pair_size k S).1)

end Sarkozy.RecordInduction.UpperPrime.RootFrame
