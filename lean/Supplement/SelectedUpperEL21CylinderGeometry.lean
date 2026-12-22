module

public import Supplement.SelectedUpperEL21Cylinders
public import Supplement.SelectedUpperDoubleChamberChart
public import Supplement.SelectedUpperRectangleCount

/-! Transport the integer mask tests to the physical EL21 cut and its exact half-edges. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.DoubleChamber.EL21

open Finset Sarkozy.Labellings Sarkozy.Extraction Sarkozy.ExtractionK Sarkozy.SpectralD

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

abbrev Edge := Site × Site
abbrev site := Chart.dec
def edgeAt (i : Idx) : Edge := (site (left i),site (right i))
def internalAt (i : Fin 24) : Edge := (site internalList[i].1,site internalList[i].2)

theorem site_inj : Function.Injective site := by
  change ∀ i j, site i = site j → i=j
  decide +kernel
theorem edge_inj : Function.Injective edgeAt := by
  change ∀ i j, edgeAt i = edgeAt j → i=j
  decide +kernel
theorem internal_inj : Function.Injective internalAt := by
  change ∀ i j, internalAt i = internalAt j → i=j
  decide +kernel

def edges (b : Idx → Bool) := (univ.filter (fun k => b k)).image edgeAt
def sites (b : Vtx → Bool) := (univ.filter (fun k => b k)).image site
def allEdges := univ.image edgeAt
def P (r : Data) := edges (pos r)
def A (r : Data) := edges (neg r)
def F (r : Data) := allEdges \ (P r ∪ A r)
def W (r : Data) : Fin 2 → Edge := ![edgeAt r.first,edgeAt r.second]
def X (r : Data) := sites (inX r)
def Y (r : Data) := sites (inY r)
def family (i : Row) := cls allEdges (P (data i)) (A (data i))

theorem cross_eq : (DoubleChamber.data .el).crossPairs = allEdges := by
  rw [DoubleChamber.cross_eq .el]
  decide +kernel

def innerEdges : Finset Edge := univ.image internalAt

theorem half_eq : (DoubleChamber.data .el).halfGraph.E = univ.image internalAt := by
  have h : ∀ i j : Site, edge .el i.val j.val = true ↔ (i,j) ∈ innerEdges := by decide +kernel
  ext ⟨i,j⟩
  exact (((DoubleChamber.data .el).mem_halfGraph (i,j)).trans (mem_edge .el i.val j.val)).trans (h i j)

theorem edge_mem (b : Idx → Bool) (k : Idx) : edgeAt k ∈ edges b ↔ b k := by
  constructor
  · intro h
    obtain ⟨j,hj,heq⟩ := mem_image.mp h
    obtain rfl := edge_inj heq
    exact (mem_filter.mp hj).2
  · intro h
    exact mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

theorem site_mem (b : Vtx → Bool) (k : Vtx) : site k ∈ sites b ↔ b k := by
  constructor
  · intro h
    obtain ⟨j,hj,heq⟩ := mem_image.mp h
    obtain rfl := site_inj heq
    exact (mem_filter.mp hj).2
  · intro h
    exact mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

theorem edge_sub (b : Idx → Bool) : edges b ⊆ allEdges := image_subset_image (filter_subset _ _)

theorem free_edges (r : Data) : F r = edges (alive r) := by
  ext e
  by_cases he : e ∈ allEdges
  · obtain ⟨k,_,rfl⟩ := mem_image.mp he
    rw [F,mem_sdiff,mem_union,P,A,edge_mem,edge_mem,edge_mem]
    simp [allEdges,alive]
  · have hF : e ∉ F r := fun h => he (mem_sdiff.mp h).1
    have hE : e ∉ edges (alive r) := fun h => he (edge_sub _ h)
    simp [hF,hE]

theorem count_edges (b : Idx → Bool) :
    (edges b).card = (univ.filter (fun k => b k)).card := card_image_of_injective _ edge_inj

theorem wit_left (r : Data) (j : Vtx) : site j ∈ witV (W r) ↔ inV r j := by
  simp only [witV,mem_image,mem_univ,true_and,Fin.exists_fin_two,W,Matrix.cons_val_zero,Matrix.cons_val_one,
    edgeAt,site_inj.eq_iff,inV,decide_eq_true_eq]
  exact or_congr eq_comm eq_comm
theorem wit_right (r : Data) (j : Vtx) : site j ∈ witW (W r) ↔ inW r j := by
  simp only [witW,mem_image,mem_univ,true_and,Fin.exists_fin_two,W,Matrix.cons_val_zero,Matrix.cons_val_one,
    edgeAt,site_inj.eq_iff,inW,decide_eq_true_eq]
  exact or_congr eq_comm eq_comm

private theorem covered_one (r : Data) (k : Idx) :
    (∃ a, ((W r) a).1=(edgeAt k).1) ↔ inV r (left k) := by
  rw [←wit_left]
  simp [witV,edgeAt]
private theorem covered_two (r : Data) (k : Idx) :
    (∃ a, ((W r) a).2=(edgeAt k).2) ↔ inW r (right k) := by
  rw [←wit_right]
  simp [witW,edgeAt]

variable (i : Row) (h : RowSound i.1 (data i))

include h in
theorem class_data : IsClassDatum allEdges (P (data i),A (data i)) := by
  refine ⟨edge_sub _,edge_sub _, disjoint_left.mpr ?_⟩
  intro e he ha
  obtain ⟨k,_,rfl⟩ := mem_image.mp (edge_sub _ he)
  have hn := h.2.2.2.2.2.2.2.1 k
  exact hn ⟨(edge_mem _ _).mp he,(edge_mem _ _).mp ha⟩

include h in
theorem witness : IsWitness allEdges (P (data i)) (A (data i)) (W (data i)) := by
  obtain ⟨_,_,_,hf,hs,hx,hy,_,hd,_⟩ := h
  refine ⟨?_,?_,?_,?_⟩
  · intro j
    fin_cases j
    · exact (edge_mem _ _).mpr hf
    · exact (edge_mem _ _).mpr hs
  · intro a b hab
    fin_cases a <;> fin_cases b <;> first | rfl | exact (hx (site_inj hab)).elim | exact (hx (site_inj hab.symm)).elim
  · intro a b hab
    fin_cases a <;> fin_cases b <;> first | rfl | exact (hy (site_inj hab)).elim | exact (hy (site_inj hab.symm)).elim
  · intro e he hv hw
    obtain ⟨k,_,rfl⟩ := mem_image.mp he
    exact (hd k ⟨(covered_one _ _).mp hv,(covered_two _ _).mp hw⟩).imp
      (edge_mem _ _).mpr (edge_mem _ _).mpr

include h in
theorem cover : IsCover allEdges (P (data i)) (A (data i)) (W (data i)) (X (data i)) (Y (data i)) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hv,hc,_⟩ := h
  refine ⟨?_,?_,?_⟩
  · intro j hj
    fin_cases j <;> apply (hv _).1 _ ((site_mem _ _).mp hj) <;> simp [inV]
  · intro j hj
    fin_cases j <;> apply (hv _).2 _ ((site_mem _ _).mp hj) <;> simp [inW]
  · intro e he ho
    have heall : e ∈ allEdges := (mem_union.mp he).elim (fun h => edge_sub _ h) fun h => (mem_sdiff.mp h).1
    obtain ⟨k,_,rfl⟩ := mem_image.mp heall
    have hh : edgeAt k ∈ P (data i) ∪ F (data i) := he
    rw [free_edges,mem_union,P,edge_mem,edge_mem] at hh
    have hn : ¬(inV (data i) (left k) ∧ inW (data i) (right k)) := fun h =>
      ho ⟨(covered_one _ _).mpr h.1,(covered_two _ _).mpr h.2⟩
    exact (hc k hh hn).imp (site_mem _ _).mpr (site_mem _ _).mpr

end Sarkozy.RecordInduction.UpperPrime.DoubleChamber.EL21
