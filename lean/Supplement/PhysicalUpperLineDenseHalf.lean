module

public import Supplement.PhysicalUpperLineDenseGeometry
public import Sarkozy.Cuts.CutTransport

/-! The induced half graph of each physical dense merge on its actual
eighteen sites, with its affine-square-invariant probability law. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge
open Finset Sarkozy.Labellings Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.SpectralC

abbrev V (s : Bool) := (LineSwap.state s).1.field.Obj × (LineSwap.state s).2.field.Obj × Fin 1
abbrev G (s : Bool) := fieldGraph (LineSwap.state s).1.field (LineSwap.state s).2.field (Fin 1)

noncomputable def halfChart (s : Bool) : I ≃ V s where
  toFun i := ((site s i).1,(site s i).2,0)
  invFun x := (Equiv.ofBijective _ (chart s)).symm (x.1,x.2.1)
  left_inv i := (Equiv.ofBijective _ (chart s)).symm_apply_apply i
  right_inv x := by
    have h := (Equiv.ofBijective _ (chart s)).apply_symm_apply (x.1,x.2.1)
    change site s ((Equiv.ofBijective _ (chart s)).symm (x.1,x.2.1))=(x.1,x.2.1) at h
    simp only [h]
    rcases x with ⟨u,v,j⟩
    fin_cases j
    rfl

noncomputable def halfGraph (s : Bool) : OrientedGraph I where
  E := univ.filter fun e => (halfChart s e.1, halfChart s e.2)∈(G s).E
  loopless _ h := (G s).loopless _ (mem_filter.mp h).2
  oriented _ _ h h' := (G s).oriented _ _ (mem_filter.mp h).2 (mem_filter.mp h').2

theorem half_edges (s : Bool) (i j : I) :
    (i,j)∈(halfGraph s).E ↔ (halfChart s i,halfChart s j)∈(G s).E := by simp [halfGraph]

theorem chart_edges (s : Bool) (u v : V s) :
    (u,v)∈(G s).E ↔ ((halfChart s).symm u,(halfChart s).symm v)∈(halfGraph s).E := by
  rw [half_edges,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

variable {p : ℕ} [Fact p.Prime] {s : Bool}
variable (hn : (injLabellings (ZMod p) (G s)).Nonempty)

include hn in
theorem chart_nonempty : (injLabellings (ZMod p) (halfGraph s)).Nonempty := by
  obtain ⟨x,hx⟩ := hn
  exact ⟨_,(Cuts.inj_iso _ _ (halfChart s).symm (chart_edges s) x).mp hx⟩

noncomputable abbrev halfLaw := graphLaw (halfGraph s) (chart_nonempty hn)

theorem chart_law : (graphLaw _ hn).map (fun x i => x (halfChart s i)) = halfLaw hn := by
  apply law_eq_of_expect
  intro f
  rw [FiniteLaw.expect_map]
  exact (Cuts.graphLaw_iso _ _ (halfChart s).symm (chart_edges s) hn (chart_nonempty hn) f).symm

theorem chart_affine (a c : ZMod p) (x : I → ZMod p) (hs : a≠0) (h : IsSquare a) :
    (halfLaw hn).weight (affLab a c x)=(halfLaw hn).weight x :=
  graphLaw_weight_affine' p _ _ ((quadraticChar_one_iff_isSquare hs).mpr h) c x

end Sarkozy.RecordInduction.UpperRepair.DenseMerge
