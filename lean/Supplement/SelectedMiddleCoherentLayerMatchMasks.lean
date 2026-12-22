module

public import Supplement.SelectedMiddleCoherentLayerMatchData

/-! Classification of the edge masks in the soft expansion. Two disjoint
edges give an augmented matching. In every other nonempty mask there are
free trace vertices on both sides, also for a two-edge star. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.CoherentLayer.Matching
open Finset Sarkozy.PartV.CoherentDictionary

def mask (M : Finset (Fin 12)) (i j : Fin 6) : Bool := decide ((i,j)∈M.image codeEdge)

theorem mask_iff {M : Finset (Fin 12)} {i j} : mask M i j=true ↔ ∃ e∈M,codeEdge e=(i,j) := by
  simp [mask]

theorem mask_le_full {M : Finset (Fin 12)} {i j} (h : mask M i j=true) : fullEdge i j=true := by
  obtain ⟨e,_,he⟩ := mask_iff.mp h
  exact (full_edge_indices i j).mpr ⟨e,he⟩

theorem mask_of_picked {M : Finset (Fin 12)} {e f : Fin 12} (he : e∈M) (hf : f∈M) {i j}
    (h : pickedEdges e f i j=true) : mask M i j=true := by
  rcases of_decide_eq_true h with h|h
  · exact mask_iff.mpr ⟨e,he,h.symm⟩
  · exact mask_iff.mpr ⟨f,hf,h.symm⟩

private theorem freeRow : ∀ sc∈dictionary39,∀ a : Fin 6, ∃ i j,
    halfFeature false sc.1 i=true ∧ halfFeature true sc.1 j=true ∧ i≠a ∧ fullEdge a j=false := by decide +kernel

private theorem freeCol : ∀ sc∈dictionary39,∀ b : Fin 6, ∃ i j,
    halfFeature false sc.1 i=true ∧ halfFeature true sc.1 j=true ∧ fullEdge i b=false ∧ j≠b := by decide +kernel

theorem classify (M : Finset (Fin 12)) (nonempty : M.Nonempty) (sc : Support × ℚ) (hs : sc∈dictionary39) :
    (∃ e∈M,∃ f∈M, (codeEdge e).1≠(codeEdge f).1 ∧ (codeEdge e).2≠(codeEdge f).2) ∨
    ∃ i j,halfFeature false sc.1 i=true ∧ halfFeature true sc.1 j=true ∧
      (∀ b,mask M i b=false) ∧ (∀ a,mask M a j=false) := by
  classical
  apply or_iff_not_imp_left.mpr;intro h
  have adjacent {e f : Fin 12} (he : e∈M) (hf : f∈M) (hr : (codeEdge e).1≠(codeEdge f).1) :
      (codeEdge e).2=(codeEdge f).2 := by by_contra hc;exact h ⟨e,he,f,hf,hr,hc⟩
  obtain ⟨e,me⟩ := nonempty
  by_cases alt : ∃ f∈M,(codeEdge e).1≠(codeEdge f).1
  · obtain ⟨f,mf,hrow⟩ := alt
    have same {g} (mg : g∈M) : (codeEdge g).2=(codeEdge e).2 := by
      by_cases q : (codeEdge g).1=(codeEdge e).1
      · exact (adjacent mg mf (q ▸ hrow)).trans (adjacent me mf hrow).symm
      · exact adjacent mg me q
    obtain ⟨i,j,hi,hj,hfull,haway⟩ := freeCol sc hs (codeEdge e).2
    refine ⟨i,j,hi,hj,?_,?_⟩
    · intro b;apply Bool.eq_false_iff.mpr;intro m
      obtain ⟨g,mg,hg⟩ := mask_iff.mp m
      have b' : b=(codeEdge e).2 := (congrArg Prod.snd hg).symm.trans (same mg)
      rw [←b',mask_le_full m] at hfull;contradiction
    · intro a;apply Bool.eq_false_iff.mpr;intro m
      obtain ⟨g,mg,hg⟩ := mask_iff.mp m
      exact haway ((congrArg Prod.snd hg).symm.trans (same mg))
  · have same {g} (mg : g∈M) : (codeEdge g).1=(codeEdge e).1 := by by_contra hc;exact alt ⟨g,mg,Ne.symm hc⟩
    obtain ⟨i,j,hi,hj,haway,hfull⟩ := freeRow sc hs (codeEdge e).1
    refine ⟨i,j,hi,hj,?_,?_⟩
    · intro b;apply Bool.eq_false_iff.mpr;intro m
      obtain ⟨g,mg,hg⟩ := mask_iff.mp m
      exact haway ((congrArg Prod.fst hg).symm.trans (same mg))
    · intro a;apply Bool.eq_false_iff.mpr;intro m
      obtain ⟨g,mg,hg⟩ := mask_iff.mp m
      have a' : a=(codeEdge e).1 := (congrArg Prod.fst hg).symm.trans (same mg)
      rw [←a',mask_le_full m] at hfull;contradiction

end Sarkozy.RecordInduction.MiddleRoot.CoherentLayer.Matching
