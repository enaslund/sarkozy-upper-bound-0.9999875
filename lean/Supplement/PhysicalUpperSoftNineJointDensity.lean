module

public import Supplement.PhysicalUpperSoftNineHalfDensity
public import Supplement.PhysicalUpperSoftNineNormalized

/-! Splitting the eighteen-site signed graph at the pinned nine coordinates
recovers the dense physical cross kernel and the two internal densities. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Insertion
open Finset Sarkozy.Labellings Sarkozy.SpectralC Sarkozy.PartVRecords
variable {p : ℕ} [Fact p.Prime]

abbrev left (i : I) : Whole := i.castAdd 9
abbrev right (i : I) : Whole := Fin.natAdd 9 i
def pack (x y : I → ZMod p) (v : Whole) : ZMod p := Sum.elim x y ((finSumFinEquiv (m:=9) (n:=9)).symm v)

omit [Fact p.Prime] in
theorem pack_left (x y : I → ZMod p) (i : I) : pack x y (left i)=x i := by
  exact congrArg (Sum.elim x y) ((finSumFinEquiv (m:=9) (n:=9)).symm_apply_apply (Sum.inl i))

omit [Fact p.Prime] in
theorem pack_right (x y : I → ZMod p) (i : I) : pack x y (right i)=y i := by
  exact congrArg (Sum.elim x y) ((finSumFinEquiv (m:=9) (n:=9)).symm_apply_apply (Sum.inr i))

private theorem pinned_image : pinned=univ.map ⟨left,Fin.castAdd_injective 9 9⟩ := by decide +kernel

theorem pinned_prod {T : Type*} [CommMonoid T] (f : Whole → T) :
    (∏ v ∈ pinned,f v)=∏ i : I,f (left i) := by rw [pinned_image,prod_map]; rfl

omit [Fact p.Prime] in
theorem whole_inj (x y : I → ZMod p) :
    Set.InjOn (pack x y) (univ : Finset Whole) ↔
      Set.InjOn x (univ : Finset I) ∧ Set.InjOn y (univ : Finset I) ∧ ∀ i j,x i≠y j := by
  simp only [coe_univ,Set.injOn_univ]
  constructor
  · intro h
    refine ⟨fun i j eq => Fin.castAdd_injective 9 9 (h (a₁:=left i) (a₂:=left j) (by simpa only [pack_left] using eq)),?_,?_⟩
    · intro i j eq
      apply Fin.ext
      have hh := congrArg Fin.val (h (a₁:=right i) (a₂:=right j) (by simpa only [pack_right] using eq))
      simp only [right,Fin.val_natAdd] at hh
      omega
    · intro i j eq
      have hh := congrArg Fin.val (h (a₁:=left i) (a₂:=right j) (by simpa only [pack_left,pack_right] using eq))
      simp only [left,right,Fin.val_castAdd,Fin.val_natAdd] at hh
      omega
  · rintro ⟨hx,hy,dis⟩ u v eq
    obtain ⟨a,rfl⟩ := (finSumFinEquiv (m:=9) (n:=9)).surjective u
    obtain ⟨b,rfl⟩ := (finSumFinEquiv (m:=9) (n:=9)).surjective v
    apply congrArg _
    cases a with
    | inl i =>
      cases b with
      | inl j => exact congrArg Sum.inl (hx (by simpa [pack] using eq))
      | inr j => exact (dis i j (by simpa [pack] using eq)).elim
    | inr i =>
      cases b with
      | inl j => exact (dis j i (by simpa [pack] using eq.symm)).elim
      | inr j => exact congrArg Sum.inr (hy (by simpa [pack] using eq))

omit [Fact p.Prime] in
theorem pinned_inj (x y : I → ZMod p) : Set.InjOn (pack x y) pinned ↔ Set.InjOn x (univ : Finset I) := by
  rw [pinned_image,Finset.coe_map,coe_univ,Set.image_univ,Set.injOn_univ]
  constructor
  · intro h i j e
    have test : pack x y (left i)=pack x y (left j) := (pack_left x y i).trans (e.trans (pack_left x y j).symm)
    have eq : left i=left j := h (Set.mem_range_self i) (Set.mem_range_self j) test
    exact Fin.castAdd_injective 9 9 eq
  · intro h
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ e
    change pack x y (left i)=pack x y (left j) at e
    exact congrArg left (h (by simpa only [pack_left] using e))

private theorem ordering : (∀ i j : I,(left i<left j ↔ i<j) ∧ (right i<right j ↔ i<j) ∧
    left i<right j ∧ ¬right i<left j) := by decide +kernel

private theorem same_left (k : Fin 3) (D : Coeff) (x y : I → ZMod p) (i j : I) :
    ordered (joint k D) (pack x y) (left i) (left j)=ordered (old k) x i j := by
  simp only [ordered,(ordering i j).1,pair,joint,finSumFinEquiv_symm_apply_castAdd,pack_left]

private theorem same_right (k : Fin 3) (D : Coeff) (x y : I → ZMod p) (i j : I) :
    ordered (joint k D) (pack x y) (right i) (right j)=ordered (old k) y i j := by
  simp only [ordered,(ordering i j).2.1,pair,joint,finSumFinEquiv_symm_apply_natAdd,pack_right]

noncomputable def cross (D : Coeff) (x y : I → ZMod p) (i j : I) := 1+(D i j:ℝ)*chiRe (y j-x i)

private theorem forward (k : Fin 3) (D : Coeff) (x y : I → ZMod p) (i j : I) :
    ordered (joint k D) (pack x y) (left i) (right j)=cross D x y i j := by
  simp only [ordered,(ordering i j).2.2.1,ite_true,pair,joint,finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd,pack_left,pack_right,cross]

private theorem backward (k : Fin 3) (D : Coeff) (x y : I → ZMod p) (i j : I) :
    ordered (joint k D) (pack x y) (right i) (left j)=1 := ite_eq_right (ordering i j).2.2.2

theorem pinned_rectangle (k : Fin 3) (D : Coeff) (x y : I → ZMod p) :
    rectangle (joint k D) pinned (pack x y)=rectangle (old k) univ x := by
  simp only [rectangle,pinned_prod,same_left]

theorem whole_rectangle (k : Fin 3) (D : Coeff) (x y : I → ZMod p) :
    rectangle (joint k D) univ (pack x y)=rectangle (old k) univ x*(∏ i,∏ j,cross D x y i j)*rectangle (old k) univ y := by
  let f := ordered (joint k D) (pack x y)
  have l (i : I) : (∏ j,f (left i) j)=(∏ j,ordered (old k) x i j)*(∏ j,cross D x y i j) := by
    rw [Fin.prod_univ_add (a:=9) (b:=9)]
    simp only [f,same_left,forward]
  have r (i : I) : (∏ j,f (right i) j)=∏ j,ordered (old k) y i j := by
    rw [Fin.prod_univ_add (a:=9) (b:=9)]
    simp only [f,backward,prod_const_one,one_mul,same_right]
  change (∏ i,∏ j,f i j)=_
  rw [Fin.prod_univ_add (a:=9) (b:=9)]
  simp only [l,r,prod_mul_distrib,rectangle]

theorem pinned_kernel (k : Fin 3) (D : Coeff) (h) (x y : I → ZMod p) :
    (graphPrefix (joint k D) h pinned).value (pack x y)=internal p k x := by
  change (if Set.InjOn (pack x y) pinned then _ else 0)=if Set.InjOn x (univ : Finset I) then _ else 0
  simp only [pinned_inj,pinned_rectangle]

private theorem masks (A B C : Prop) [Decidable A] [Decidable B] [Decidable C] (a b c : ℝ) :
    (if A ∧ B ∧ C then a*c*b else 0) = (if A then a else 0)*(if B then b else 0)*
      ((if C then 1 else 0)*c) := by
  by_cases ha : A <;> by_cases hb : B <;> by_cases hc : C <;> simp [ha,hb,hc,mul_right_comm]

theorem cross_kernel (D : Coeff) (x y : I → ZMod p) :
    channelH D x y=(if ∀ i j,x i≠y j then 1 else 0)*(∏ i,∏ j,cross D x y i j) := rfl

theorem whole_kernel (k : Fin 3) (D : Coeff) (h) (x y : I → ZMod p) :
    (graphPrefix (joint k D) h univ).value (pack x y)=internal p k x*internal p k y*channelH D x y := by
  rw [cross_kernel]
  simp only [internal,graphPrefix,whole_inj,whole_rectangle]
  exact masks _ _ _ _ _ _

end Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Insertion
