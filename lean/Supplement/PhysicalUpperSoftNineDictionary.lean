module

public import Supplement.PhysicalUpperSoftNineSchur

/-! Restrict a coefficient matrix to the common dictionary of stars that occur
in either of the two physical kernels. The smaller synthesis thus pays only for
features actually present in the old or the new density. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars
open Finset Sarkozy.SpectralD.StarMatrix Sarkozy.SpectralC
open scoped BigOperators ComplexConjugate

section Compression
variable {U V : Type*} [Fintype U] [Fintype V] (e : V ↪ U)

private theorem sum_on_range {A : Type*} [AddCommMonoid A] (f : U → A)
    (hz : ∀ i, (¬∃ j, e j=i) → f i=0) : ∑ i,f i = ∑ j,f (e j) := by
  classical
  rw [←sum_map univ e f]
  exact (sum_subset (subset_univ _) fun i _ hi => hz i (by simpa using hi)).symm

private noncomputable def pad (x : V → ℂ) : U → ℂ := Function.extend e x (fun _ => 0)

omit [Fintype U] [Fintype V] in
private theorem pad_out (x : V → ℂ) (i : U) (hi : ¬∃ j, e j=i) : pad e x i = 0 :=
  Function.extend_apply' x (fun _ => 0) i hi

omit [Fintype U] [Fintype V] in
private theorem pad_in (x : V → ℂ) (i : V) : pad e x (e i) = x i :=
  e.injective.extend_apply x (fun _ => 0) i

private theorem pad_norm (x : V → ℂ) : vnorm (pad e x) = vnorm x := by
  unfold vnorm
  rw [sum_on_range e _ (fun i hi => by simp [pad_out e x i hi])]
  simp only [pad_in]

theorem compressed_norm {M : U → U → ℂ} {c : ℝ} (h : NormLe M c) :
    NormLe (fun i j => M (e i) (e j)) c := by
  intro x y
  have b := h (pad e x) (pad e y)
  rw [pad_norm,pad_norm] at b
  unfold bform at *
  rw [sum_on_range e _ (fun i hi => by simp [pad_out e x i hi])] at b
  have inner (i : V) : (∑ j : U,conj (pad e x (e i))*M (e i) j*pad e y j) =
      ∑ j : V,conj (x i)*M (e i) (e j)*y j := by
    rw [sum_on_range e _ (fun j hj => by simp [pad_out e y j hj])]
    simp only [pad_in]
  simpa only [inner] using b

end Compression

/-- Exactly the higher leaf sets appearing in an old or new row or column. -/
def dictionary (O N : Coeff) : Finset (Finset I) :=
  (supports I).filter fun S => ∃ i : I,
    (∏ j ∈ S,O i j)≠0 ∨ (∏ j ∈ S,N i j)≠0 ∨
    (∏ j ∈ S,O j i)≠0 ∨ (∏ j ∈ S,N j i)≠0

def includeKey (O N : Coeff) : Feat I (dictionary O N) ↪ Feat I (supports I) :=
  Function.Embedding.sumMap (Function.Embedding.refl I)
    (Function.Embedding.subtypeMap (Function.Embedding.refl _) (by
      intro S h
      exact (mem_filter.mp h).1))

end Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars
