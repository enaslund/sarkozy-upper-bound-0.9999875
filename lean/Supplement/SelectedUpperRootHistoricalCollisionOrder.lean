module

public import Supplement.SelectedUpperRootCoincidenceWeight

/-! A fixed elimination order for each 36-site cut.  The upper count for a
single collision uses the actual earlier neighbours of each site. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.RootFrame.Coincidence.Ordered

open Finset Sarkozy.Extraction Sarkozy.F3Kernel Sarkozy.SpectralD Sarkozy.Labellings

noncomputable def chart : (c : Cut) → Fin 36 ≃ Site c
  | .chamber => GraphData.equiv20 | .layer => GraphData.equiv22

private def internal : Cut → Fin 36 → Fin 36 → Bool
  | .chamber => GraphData.internal20 | .layer => GraphData.internal22
private def cross : Cut → Fin 36 → Fin 36 → Bool
  | .chamber => GraphData.cross20 | .layer => GraphData.cross22

private theorem mem_neighbors {U : Type*} [Fintype U] [DecidableEq U] (G : OrientedGraph U) (u v : U) :
    v ∈ rowsAdj G u ↔ (u,v) ∈ G.E ∨ (v,u) ∈ G.E := by
  simp only [rowsAdj,mem_filter,mem_univ,true_and,or_comm]

set_option maxRecDepth 20000 in
private theorem adj_true (c : Cut) (u v : Fin 36) :
    internal c u v = true ↔ chart c v ∈ rowsAdj (physical c).halfGraph (chart c u) := by
  rw [mem_neighbors]
  cases c with
  | chamber =>
    change GraphData.internal20 u v=true ↔
      (GraphData.equiv20 u,GraphData.equiv20 v) ∈ Root.LL20.halfGraph.E ∨ (GraphData.equiv20 v,GraphData.equiv20 u) ∈ Root.LL20.halfGraph.E
    exact (GraphData.internal20_eq u v).trans (by simp only [graphAdj,GraphData.graph20,GraphData.mem_pullbackGraph])
  | layer =>
    change GraphData.internal22 u v=true ↔
      (GraphData.equiv22 u,GraphData.equiv22 v) ∈ Root.LL22.halfGraph.E ∨ (GraphData.equiv22 v,GraphData.equiv22 u) ∈ Root.LL22.halfGraph.E
    exact (GraphData.internal22_eq u v).trans (by simp only [graphAdj,GraphData.graph22,GraphData.mem_pullbackGraph])

private theorem cross_true (c : Cut) (u v : Fin 36) :
    cross c u v = true ↔ chart c u ∈ rowsN (physical c).sgn (chart c v) := by
  change cross c u v=true ↔ chart c u ∈ univ.filter (fun j => (physical c).sgn j (chart c v) ≠ 0)
  rw [mem_filter]
  simp only [mem_univ,true_and]
  cases c with
  | chamber => exact GraphData.cross20_eq u v
  | layer => exact GraphData.cross22_eq u v

def permutation : Cut → Vector ℕ 36
  | .chamber => #v[17, 35, 33, 31, 15, 7, 6, 29, 8, 3, 19, 5, 11, 18, 23, 1, 21, 16, 9, 13, 10, 26, 28, 14, 12, 34, 25, 0, 24, 32, 20, 4, 22, 27, 30, 2]
  | .layer => #v[0, 21, 27, 32, 18, 14, 28, 24, 4, 19, 29, 13, 8, 10, 17, 1, 6, 31, 12, 33, 34, 15, 7, 30, 25, 35, 23, 5, 26, 2, 9, 16, 11, 3, 22, 20]

def profile : Cut → Vector ℕ 36
  | .chamber => #v[17, 20, 20, 19, 16, 15, 15, 18, 15, 14, 17, 15, 16, 17, 17, 13, 16, 16, 15, 17, 15, 17, 17, 15, 16, 20, 17, 13, 17, 19, 15, 14, 16, 17, 18, 13]
  | .layer => #v[11, 18, 18, 19, 16, 16, 18, 17, 13, 16, 18, 15, 13, 14, 16, 12, 14, 19, 15, 19, 20, 16, 14, 19, 17, 20, 18, 14, 17, 12, 14, 16, 14, 13, 17, 17]


def rankAt (c : Cut) (v : Fin 36) : ℕ := (permutation c).get v
def profileAt (c : Cut) (v : Fin 36) : ℕ := (profile c).get v

noncomputable def rank (c : Cut) (v : Site c) : ℕ := rankAt c ((chart c).symm v)

private theorem rank_distinct (c : Cut) : ∀ a b : Fin 36, rankAt c a=rankAt c b → a=b := by
  cases c <;> decide +kernel

theorem rank_injective (c : Cut) : Function.Injective (rank c) := by
  intro u v h
  exact (chart c).symm.injective (rank_distinct c _ _ h)

private def neighbors (c : Cut) (v : Fin 36) := univ.filter (fun u => internal c v u = true)
private def earlier (c : Cut) (v : Fin 36) :=
  univ.filter (fun u => internal c v u = true ∧ rankAt c u < rankAt c v)
private def support (c : Cut) (v : Fin 36) := univ.filter (fun u => cross c u v = true)

private theorem cards (c : Cut) (v : Fin 36) :
    ((neighbors c v).card=rowsDeg0 (physical c).halfGraph (chart c v)) ∧
    ((support c v).card=collisionR (physical c).sgn (chart c v)) := by
  constructor
  · have h : (neighbors c v).map (chart c).toEmbedding = rowsAdj (physical c).halfGraph (chart c v) := by
      ext u
      obtain ⟨u,rfl⟩ := (chart c).surjective u
      simp only [neighbors,mem_map_equiv,Equiv.symm_apply_apply,mem_filter,mem_univ,true_and,adj_true]
    exact (card_map ..).symm.trans (congrArg Finset.card h)
  · have h : (support c v).map (chart c).toEmbedding = rowsN (physical c).sgn (chart c v) := by
      ext u
      obtain ⟨u,rfl⟩ := (chart c).surjective u
      simp only [support,mem_map_equiv,Equiv.symm_apply_apply,mem_filter,mem_univ,true_and,cross_true]
    exact (card_map ..).symm.trans (congrArg Finset.card h)

private theorem before_bound (c : Cut) (i j : Site c) (v : Fin 36) :
    ((rowsAdj (physical c).halfGraph (chart c v)) ∩
      collisionBefore (fun _ _ => rank c) i j (chart c v)).card ≤ (earlier c v).card := by
  rw [←card_map (f:=(chart c).toEmbedding)]
  apply card_le_card
  intro u hu
  obtain ⟨u,rfl⟩ := (chart c).surjective u
  simp only [mem_inter,collisionBefore,mem_filter,mem_univ,true_and,rank,
    Equiv.symm_apply_apply,←adj_true] at hu
  simp only [mem_map_equiv,Equiv.symm_apply_apply,earlier,mem_filter,mem_univ,true_and]
  exact ⟨hu.1,hu.2.2⟩

set_option maxRecDepth 50000 in
private theorem profile_data (c : Cut) : ∀ v : Fin 36,
    min ((neighbors c v).card+(support c v).card)
      ((support c v).card+1+(earlier c v).card) ≤ profileAt c v := by
  cases c <;> decide +kernel

theorem site_bound (c : Cut) (i j : Site c) {v : Site c} (hv : v ≠ i) :
    collisionT (physical c).halfGraph (physical c).sgn (fun _ _ => rank c) i j v ≤
      profileAt c ((chart c).symm v) := by
  obtain ⟨v,rfl⟩ := (chart c).surjective v
  rw [Equiv.symm_apply_apply]
  apply le_trans _ (profile_data c v)
  have hc := cards c v
  rw [hc.1,hc.2]
  apply le_min (collisionT_le _ _ _ hv)
  have he := before_bound c i j v
  unfold collisionT
  split_ifs <;> omega

end Sarkozy.RecordInduction.UpperPrime.RootFrame.Coincidence.Ordered
