module

public import Supplement.SelectedOrdinaryMarginalGram

/-! Partition the ordinary marginal trace support by the last exterior root. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Marginal
open Finset Sarkozy.JointRows Sarkozy.ExtractionK Sarkozy.Labellings Sarkozy.Target Sarkozy.SecondOrder
variable {p : ℕ} [Fact p.Prime]

abbrev labels (b x : Flat p) : V→ZMod p := Sum.elim b x
def roots (b x : Flat p) (i : I) (T : Key) : Finset (ZMod p) := (T.erase (Sum.inr i)).image (labels b x)
noncomputable def strand (b x : Flat p) (i : I) : ℝ :=
  ∑T∈group i,(weight T:ℝ)*tau p (roots b x i T) (x i)

theorem labels_inj {b x : Flat p} (hb : Function.Injective b) (good : x∈S b) : Function.Injective (labels b x) := by
  obtain ⟨inj,sep,_⟩:=(row_mem hb x).mp good
  rintro (i|i) (j|j) h
  · exact congrArg Sum.inl (hb h)
  · exact (sep j i h.symm).elim
  · exact (sep i j h).elim
  · exact congrArg Sum.inr (inj h)

omit [Fact p.Prime] in
theorem roots_update (b x : Flat p) (i : I) (T : Key) (z : ZMod p) :
    roots b (Function.update x i z) i T=roots b x i T := by
  apply image_congr
  rintro (j|j) hj
  · rfl
  · have ne : j≠i := fun eq=>(mem_erase.mp hj).1 (congrArg Sum.inr eq)
    exact Function.update_of_ne ne z x

theorem roots_card {b x : Flat p} (hb : Function.Injective b) {i : I} {z : ZMod p}
    (good : Function.update x i z∈S b) {T : Key} (h : T∈group i) :
    (roots b x i T).card=T.card-1 := by
  rw [←roots_update b x i T z,roots,card_image_of_injective _ (labels_inj hb good),card_erase_of_mem (pivot_mem h)]

theorem roots_inj {b x : Flat p} (hb : Function.Injective b) {i : I} {z : ZMod p}
    (good : Function.update x i z∈S b) : Function.Injective (fun T : group i=>roots b x i T.val) := by
  intro T U h
  simp only at h
  rw [←roots_update b x i T z,←roots_update b x i U z] at h
  have e := Finset.image_injective (labels_inj hb good) h
  apply Subtype.ext
  rw [←insert_erase (pivot_mem T.property),←insert_erase (pivot_mem U.property),e]

theorem strand_at (b x : Flat p) (i : I) (z : ZMod p) :
    strand b (Function.update x i z) i=∑T : group i,(weight T.val:ℝ)*tau p (roots b x i T.val) z := by
  simp only [strand,roots_update,Function.update_self]
  exact (sum_coe_sort (group i) (fun T=>(weight T:ℝ)*tau p (roots b x i T) z)).symm

theorem strand_dep (b : Flat p) (i : I) (x y : Flat p) (h : ∀j,j ≤ i → x j=y j) :
    strand b x i=strand b y i := by
  apply sum_congr rfl
  intro T hT
  have eq : roots b x i T=roots b y i T := by
    apply image_congr
    rintro (j|j) hj
    · rfl
    · exact h j (le_pivot hT (mem_of_mem_erase hj))
  rw [eq,h i le_rfl]

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Marginal
