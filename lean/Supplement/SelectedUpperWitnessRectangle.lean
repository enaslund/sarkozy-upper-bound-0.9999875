module

public import Supplement.SelectedUpperVaryingExposure

/-! The two witnesses of a canonical compressed class span all of its present edges. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.CompressedSize

open Finset Sarkozy.Extraction

variable {X Y : Type*} [DecidableEq X] [DecidableEq Y]

theorem exists_spanning (rank : (X × Y) → ℕ) {E S : Finset ((X × Y))}
    {d : Finset ((X × Y)) × Finset ((X × Y))} (hd : IsCompressedDatum rank E S d) :
    ∃ w : Fin 2 → (X × Y), IsWitness E d.1 d.2 w ∧
      ∀ q ∈ d.1, (∃ i, (w i).1 = q.1) ∧ (∃ j, (w j).2 = q.2) := by
  obtain ⟨e,_,⟨f,hf,rfl⟩ | ⟨_,u,v,hu,hv,rfl⟩⟩ := hd
  · refine ⟨![e,f], isWitness_datumA rank E S (mem_filter.mp hf.1).2, ?_⟩
    intro q hq
    change q ∈ {e,f} ∪ (S ∩ con E e f) at hq
    simp only [Fin.exists_fin_two,Matrix.cons_val_zero,Matrix.cons_val_one]
    rcases mem_union.mp hq with h | h
    · simp only [mem_insert,mem_singleton] at h
      rcases h with rfl | rfl <;> simp
    · rcases (mem_filter.mp (mem_inter.mp h).2).2 with rfl | rfl <;> simp
  · refine ⟨![u,v],isWitness_datumB rank E hu.1 hv.1,?_⟩
    intro q hq
    change q ∈ {e,u,v} at hq
    simp only [Fin.exists_fin_two,Matrix.cons_val_zero,Matrix.cons_val_one]
    simp only [mem_insert,mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨Or.inl (mem_filter.mp hu.1).2.2,Or.inr (mem_filter.mp hv.1).2.2⟩
    · simp
    · simp

end Sarkozy.RecordInduction.UpperPrime.CompressedSize
