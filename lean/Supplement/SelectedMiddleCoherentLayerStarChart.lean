module

public import Supplement.SelectedMiddleCoherentLayerFrameChart
public import Supplement.SelectedMiddleCoherentLayerRawMatrix

/-! The twelve singleton edges and twelve two-edge stars of the named layer
cut equal the soft star kernel of the signed six-coordinate matrix. This
identification is pointwise, including repeated field labels. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.CoherentLayer.Frame
open Finset Sarkozy.Cuts Sarkozy.Labellings Sarkozy.SpectralD Sarkozy.SpectralC
open Sarkozy.SpectralD.StarMatrix Sarkozy.PositiveRoots

def neighbors (j : Fin 6) := univ.filter fun i=>CoherentEndpoint.layerSign i j≠0

private theorem sets : ∀ j : Fin 6,
    (neighbors j).card=2 ∧ (neighbors j).map slot.toEmbedding=L21.cut.Nset (slot j) ∧
    (((L21.cut.Nset (slot j)).powerset.filter (fun S=>S.Nonempty))=
      ((L21.cut.Nset (slot j)).image singleton) ∪ {L21.cut.Nset (slot j)}) ∧
    Disjoint ((L21.cut.Nset (slot j)).image singleton) {L21.cut.Nset (slot j)} ∧
    ((L21.cut.Nset (slot j)).powerset.filter (fun S=>2≤S.card))={L21.cut.Nset (slot j)} := by decide +kernel

private theorem subset_pair {j : Fin 6} {S : Finset (Fin 6)} (hs : 2≤S.card) (hne : S≠neighbors j) :
    ∃ i∈S,i∉neighbors j := by
  by_contra! h
  exact hne (eq_of_subset_of_card_le h ((sets j).1 ▸ hs))

private theorem coeff_right {j : Fin 6} {S : Finset (Fin 6)} (hs : 2≤S.card) (hne : S≠neighbors j) : softR sign21 S j=0 := by
  obtain ⟨i,hi,h⟩ := subset_pair hs hne
  apply prod_eq_zero hi
  simpa only [neighbors,mem_filter,mem_univ,true_and,not_not,sign21,Int.cast_eq_zero] using h

private theorem coeff_left {j : Fin 6} {S : Finset (Fin 6)} (hs : 2≤S.card) (hne : S≠neighbors j) : softL sign21 j S=0 := by
  obtain ⟨i,hi,h⟩ := subset_pair hs hne
  apply prod_eq_zero hi
  have z : CoherentEndpoint.layerSign i j=0 := by simpa [neighbors] using h
  simp only [sign21,sgn_antisymm i j,z,Int.cast_zero,neg_zero]

variable {p : ℕ} [Fact p.Prime]

private theorem edge_char (h3 : p%4=3) (i j : Fin 6) (a : ZMod p) :
    (quadraticChar (ZMod p) (Spectral.sgnF L21.cut (slot i) (slot j)*a):ℝ)=sign21 i j*chiRe a := by
  have s := physical_signs i j
  have v : CoherentEndpoint.layerSign i j=1∨CoherentEndpoint.layerSign i j= -1∨CoherentEndpoint.layerSign i j=0 :=
    (by decide +kernel : ∀ i j,CoherentEndpoint.layerSign i j=1∨CoherentEndpoint.layerSign i j= -1∨CoherentEndpoint.layerSign i j=0) i j
  change (quadraticChar (ZMod p) ((L21.cut.sgn (L21.v i) (L21.v j):ZMod p)*a):ℝ)=_
  rcases v with h|h|h <;> simp [s,h,sign21,chiRe]
  exact L20Cap.chi_neg (JointRows.PaleyGauss.chi_neg_one h3) a

theorem physical_old_stars (h3 : p%4=3) (x y : L21.Half→ZMod p) :
    Spectral.starKer L21.cut x y=softStarPart sign21 (Matching.labels x) (Matching.labels y) := by
  let A := fun i j=>chiRe (y (slot j)-x (slot i))
  let R := fun j=>∏ i∈neighbors j,sign21 i j*A i j
  let L := fun i=>∏ j∈neighbors i,sign21 i j*A i j
  have c (j : Fin 6) : (∑ S∈(L21.cut.Nset (slot j)).powerset.filter (fun S=>S.Nonempty),Spectral.colChar L21.cut (slot j) S x y) =
      (∑ i,sign21 i j*A i j)+R j := by
    rw [(sets j).2.2.1,sum_union (sets j).2.2.2.1,sum_singleton,sum_image (fun _ _ _ _ h=>singleton_inj.mp h)]
    congr 1
    · rw [←(sets j).2.1,sum_map]
      simp only [Spectral.colChar,prod_singleton]
      change (∑ i∈neighbors j,(quadraticChar (ZMod p) (Spectral.sgnF L21.cut (slot i) (slot j)*(y (slot j)-x (slot i))):ℝ))=_
      simp only [edge_char h3]
      apply sum_subset (subset_univ _);intro i _ hi
      have hz : CoherentEndpoint.layerSign i j=0 := by simpa [neighbors] using hi
      simp [sign21,hz]
    · rw [Spectral.colChar,←(sets j).2.1,prod_map]
      exact prod_congr rfl (fun i _=>edge_char h3 i j _)
  have a (i : Fin 6) : (∑ S∈(L21.cut.Nset (slot i)).powerset.filter (fun S=>2≤S.card),Spectral.rowChar L21.cut (slot i) S x y)=L i := by
    rw [(sets i).2.2.2.2,sum_singleton,Spectral.rowChar,←(sets i).2.1,prod_map]
    exact prod_congr rfl (fun j _=>edge_char h3 i j _)
  have rhsR (j : Fin 6) : (∑ S∈supports (Fin 6),softR sign21 S j * ∏ i∈S,A i j)=R j := by
    rw [sum_eq_single_of_mem (s:=supports (Fin 6)) (f:=fun S=>softR sign21 S j*∏ i∈S,A i j) (neighbors j) (mem_filter.mpr ⟨mem_univ _,(sets j).1.ge⟩)
      (fun S hS hne=>by rw [coeff_right (mem_filter.mp hS).2 hne,zero_mul])]
    rw [softR,←prod_mul_distrib]
  have rhsL (i : Fin 6) : (∑ S∈supports (Fin 6),softL sign21 i S * ∏ j∈S,A i j)=L i := by
    rw [sum_eq_single_of_mem (s:=supports (Fin 6)) (f:=fun S=>softL sign21 i S*∏ j∈S,A i j) (neighbors i) (mem_filter.mpr ⟨mem_univ _,(sets i).1.ge⟩)
      (fun S hS hne=>by rw [coeff_left (mem_filter.mp hS).2 hne,zero_mul])]
    rw [softL,←prod_mul_distrib]
  rw [Spectral.starKer,←slot.sum_comp,←slot.sum_comp (fun j=>∑ S∈(L21.cut.Nset j).powerset.filter (fun S=>2≤S.card),Spectral.rowChar L21.cut j S x y)]
  simp only [c,a,sum_add_distrib]
  rw [softStarPart_eq,starPart]
  change _=(∑ i,∑ j,sign21 i j*A i j)+(∑ i,∑ S∈supports (Fin 6),softL sign21 i S*∏ j∈S,A i j)+
    ∑ S∈supports (Fin 6),∑ j,softR sign21 S j*∏ i∈S,A i j
  rw [sum_comm (s:=supports (Fin 6))]
  simp only [rhsR,rhsL]
  rw [sum_comm (f:=fun j i=>sign21 i j*A i j)]
  ring

end Sarkozy.RecordInduction.MiddleRoot.CoherentLayer.Frame
