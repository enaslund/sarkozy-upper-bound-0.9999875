module

public import Supplement.PhysicalUpperLineDenseChartDensity

/-! A rectangular array of external pins coupled to the eighteen physical
free sites. No internal edges on the pins are needed when conditioning on
distinct labels. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge.Insertion.External

open Finset Sarkozy.Labellings Sarkozy.SpectralC
open Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Insertion (graphPrefix rectangle ordered pair)

variable {m p : ℕ} [Fact p.Prime]
abbrev Sites (m : ℕ) := Fin (m+18)
abbrev Matrix (m : ℕ) := Fin m → I → ℚ
abbrev left (i : Fin m) : Sites m := i.castAdd 18
abbrev right (m : ℕ) (i : I) : Sites m := Fin.natAdd m i
def pinned (m : ℕ) : Finset (Sites m) := univ.map ⟨left,Fin.castAdd_injective m 18⟩
def pack (x : Fin m → ZMod p) (y : I → ZMod p) (v : Sites m) : ZMod p :=
  Sum.elim x y ((finSumFinEquiv (m:=m) (n:=18)).symm v)
def matrix (s : Bool) (D : Matrix m) (v u : Sites m) : ℚ :=
  match (finSumFinEquiv.symm v : Fin m ⊕ I), (finSumFinEquiv.symm u : Fin m ⊕ I) with
  | .inl _, .inl _ => 0
  | .inl i, .inr j => D i j
  | .inr j, .inl i => -D i j
  | .inr i, .inr j => original s i j

theorem matrix_unit (s : Bool) (D : Matrix m) (h : ∀ i j, |D i j|≤1) (v u : Sites m) :
    |matrix s D v u|≤1 := by
  unfold matrix
  cases (finSumFinEquiv.symm v : Fin m ⊕ I) with
  | inl i => cases (finSumFinEquiv.symm u : Fin m ⊕ I) with
             | inl j => norm_num
             | inr j => exact h i j
  | inr i => cases (finSumFinEquiv.symm u : Fin m ⊕ I) with
             | inl j => simpa only [abs_neg] using h j i
             | inr j => exact (old_edges s).1 i j

theorem matrix_skew (s : Bool) (D : Matrix m) (v u : Sites m) : matrix s D u v = -matrix s D v u := by
  unfold matrix
  cases (finSumFinEquiv.symm u : Fin m ⊕ I) with
  | inl i => cases (finSumFinEquiv.symm v : Fin m ⊕ I) <;> simp
  | inr i => cases (finSumFinEquiv.symm v : Fin m ⊕ I) with
             | inl j => rfl
             | inr j => exact (old_edges s).2.1 j i

omit [Fact p.Prime] in
theorem pack_left (x : Fin m → ZMod p) (y : I → ZMod p) (i : Fin m) : pack x y (left i)=x i :=
  congrArg (Sum.elim x y) ((finSumFinEquiv (m:=m) (n:=18)).symm_apply_apply (Sum.inl i))

omit [Fact p.Prime] in
theorem pack_right (x : Fin m → ZMod p) (y : I → ZMod p) (i : I) : pack x y (right m i)=y i :=
  congrArg (Sum.elim x y) ((finSumFinEquiv (m:=m) (n:=18)).symm_apply_apply (Sum.inr i))

theorem pinned_prod {T : Type*} [CommMonoid T] (f : Sites m → T) :
    (∏ v ∈ pinned m,f v)=∏ i : Fin m,f (left i) := by rw [pinned,prod_map]; rfl

omit [Fact p.Prime] in
theorem whole_inj (x : Fin m → ZMod p) (y : I → ZMod p) :
    Set.InjOn (pack x y) (univ : Finset (Sites m)) ↔
      Function.Injective x ∧ Set.InjOn y (univ : Finset I) ∧ ∀ i j,x i≠y j := by
  simp only [coe_univ,Set.injOn_univ]
  constructor
  · intro h
    refine ⟨fun i j eq => Fin.castAdd_injective m 18 (h (a₁:=left i) (a₂:=left j) (by simpa only [pack_left] using eq)),?_,?_⟩
    · intro i j eq
      apply Fin.ext
      have hh := congrArg Fin.val (h (a₁:=right m i) (a₂:=right m j) (by simpa only [pack_right] using eq))
      simp only [right,Fin.val_natAdd] at hh
      omega
    · intro i j eq
      have hh := congrArg Fin.val (h (a₁:=left i) (a₂:=right m j) (by simpa only [pack_left,pack_right] using eq))
      simp only [left,right,Fin.val_castAdd,Fin.val_natAdd] at hh
      omega
  · rintro ⟨hx,hy,dis⟩ u v eq
    obtain ⟨a,rfl⟩ := (finSumFinEquiv (m:=m) (n:=18)).surjective u
    obtain ⟨b,rfl⟩ := (finSumFinEquiv (m:=m) (n:=18)).surjective v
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
theorem pinned_inj (x : Fin m → ZMod p) (y : I → ZMod p) : Set.InjOn (pack x y) (pinned m) ↔ Function.Injective x := by
  rw [pinned,Finset.coe_map,coe_univ,Set.image_univ]
  constructor
  · intro h i j e
    have test : pack x y (left i)=pack x y (left j) := (pack_left x y i).trans (e.trans (pack_left x y j).symm)
    have eq : left i=left j := h (Set.mem_range_self i) (Set.mem_range_self j) test
    exact Fin.castAdd_injective m 18 eq
  · intro h
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ e
    change pack x y (left i)=pack x y (left j) at e
    exact congrArg left (h (by simpa only [pack_left] using e))

noncomputable def cross (D : Matrix m) (x : Fin m → ZMod p) (y : I → ZMod p) (i : Fin m) (j : I) :=
  1+(D i j:ℝ)*chiRe (y j-x i)
noncomputable def kernel (D : Matrix m) (x : Fin m → ZMod p) (y : I → ZMod p) :=
  (if ∀ i j,x i≠y j then (1:ℝ) else 0)*(∏ i,∏ j,cross D x y i j)

private theorem same_left (s : Bool) (D : Matrix m) (x : Fin m → ZMod p) (y : I → ZMod p) (i j : Fin m) :
    ordered (matrix s D) (pack x y) (left i) (left j)=1 := by
  unfold ordered
  split
  · simp only [pair,matrix,finSumFinEquiv_symm_apply_castAdd,Rat.cast_zero,zero_mul,add_zero]
  · rfl

private theorem same_right (s : Bool) (D : Matrix m) (x : Fin m → ZMod p) (y : I → ZMod p) (i j : I) :
    ordered (matrix s D) (pack x y) (right m i) (right m j)=ordered (original s) y i j := by
  simp only [ordered,right,Fin.natAdd_lt_natAdd_iff,pair,matrix,finSumFinEquiv_symm_apply_natAdd,pack_right]

private theorem forward (s : Bool) (D : Matrix m) (x : Fin m → ZMod p) (y : I → ZMod p) (i : Fin m) (j : I) :
    ordered (matrix s D) (pack x y) (left i) (right m j)=cross D x y i j := by
  have lt : left i < right m j := by change i.val < m+j.val; omega
  simp only [ordered,lt,ite_true,pair,matrix,finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd,pack_left,pack_right,cross]

private theorem backward (s : Bool) (D : Matrix m) (x : Fin m → ZMod p) (y : I → ZMod p) (i : I) (j : Fin m) :
    ordered (matrix s D) (pack x y) (right m i) (left j)=1 := by
  apply ite_eq_right
  change ¬m+i.val < j.val
  omega

theorem pinned_rectangle (s : Bool) (D : Matrix m) (x : Fin m → ZMod p) (y : I → ZMod p) :
    rectangle (matrix s D) (pinned m) (pack x y)=1 := by
  simp only [rectangle,pinned_prod,same_left,prod_const_one]

theorem whole_rectangle (s : Bool) (D : Matrix m) (x : Fin m → ZMod p) (y : I → ZMod p) :
    rectangle (matrix s D) univ (pack x y)=(∏ i,∏ j,cross D x y i j)*rectangle (original s) univ y := by
  let f := ordered (matrix s D) (pack x y)
  have l (i : Fin m) : (∏ j,f (left i) j)=∏ j,cross D x y i j := by
    rw [Fin.prod_univ_add (a:=m) (b:=18)]
    simp only [f,same_left,forward,prod_const_one,one_mul]
  have r (i : I) : (∏ j,f (right m i) j)=∏ j,ordered (original s) y i j := by
    rw [Fin.prod_univ_add (a:=m) (b:=18)]
    simp only [f,backward,prod_const_one,one_mul,same_right]
  change (∏ i,∏ j,f i j)=_
  rw [Fin.prod_univ_add (a:=m) (b:=18)]
  simp only [l,r,rectangle]

end Sarkozy.RecordInduction.UpperRepair.DenseMerge.Insertion.External
