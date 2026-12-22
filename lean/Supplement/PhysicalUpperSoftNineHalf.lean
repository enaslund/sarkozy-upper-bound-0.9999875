module

public import Supplement.PhysicalUpperSoftNineStars
public import Supplement.PhysicalUpperSoftNinePair
public import Sarkozy.Cuts.CutTransport

/-! The graph law in the computed nine-site chart is the induced physical
half law. In particular it has full affine-square invariance. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars
open Finset Sarkozy.Labellings Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.SpectralC

def halfChart (k : Fin 3) : I ≃ V k (Fin 1) where
  toFun i := slot (chart k i) 0
  invFun v := (chart k).symm (position v)
  left_inv i := (chart k).symm_apply_apply i
  right_inv := by
    rintro ⟨a,b,j⟩
    fin_cases j
    simp [position,slot]

def halfGraph (k : Fin 3) : OrientedGraph I where
  E := univ.filter fun e => (halfChart k e.1, halfChart k e.2)∈(G k (Fin 1)).E
  loopless _ h := (G k (Fin 1)).loopless _ (mem_filter.mp h).2
  oriented _ _ h h' := (G k (Fin 1)).oriented _ _ (mem_filter.mp h).2 (mem_filter.mp h').2

theorem half_edges (k : Fin 3) (i j : I) :
    (i,j)∈(halfGraph k).E ↔ (halfChart k i,halfChart k j)∈(G k (Fin 1)).E := by simp [halfGraph]

theorem chart_edges (k : Fin 3) (u v : V k (Fin 1)) :
    (u,v)∈(G k (Fin 1)).E ↔ ((halfChart k).symm u,(halfChart k).symm v)∈(halfGraph k).E := by
  rw [half_edges,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

variable {p : ℕ} [Fact p.Prime] {k : Fin 3}
variable (hn : (injLabellings (ZMod p) (G k (Fin 1))).Nonempty)

include hn in
theorem chart_nonempty : (injLabellings (ZMod p) (halfGraph k)).Nonempty := by
  obtain ⟨x,hx⟩ := hn
  exact ⟨_,(Cuts.inj_iso _ _ (halfChart k).symm (chart_edges k) x).mp hx⟩

noncomputable abbrev halfLaw := graphLaw (halfGraph k) (chart_nonempty hn)

theorem chart_law : (graphLaw _ hn).map (fun x i => x (halfChart k i)) = halfLaw hn := by
  apply law_eq_of_expect
  intro f
  rw [FiniteLaw.expect_map]
  exact (Cuts.graphLaw_iso _ _ (halfChart k).symm (chart_edges k) hn (chart_nonempty hn) f).symm

theorem chart_affine (s c : ZMod p) (x : I → ZMod p) (hs : s≠0) (h : IsSquare s) :
    (halfLaw hn).weight (affLab s c x)=(halfLaw hn).weight x :=
  graphLaw_weight_affine' p _ _ ((quadraticChar_one_iff_isSquare hs).mpr h) c x

end Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars
