module

public import Supplement.PhysicalUpperLineDensePinnedKernel

/-! For two disjoint eighteen-site label sets, the rectangular kernel with
36 external pins is the product of the two original dense kernels. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge.Insertion.External

open Finset Sarkozy.SpectralC Sarkozy.SpectralD.StarMatrix
variable {p : ℕ} [Fact p.Prime]

def twice (D : Coeff) : Matrix 36 := fun i =>
  Sum.elim (oriented true D) (oriented true D) ((finSumFinEquiv (m:=18) (n:=18)).symm i)

theorem flip_unit (D : Coeff) (h : ∀ i j,|D i j|≤1) (flip : Bool) : ∀ i j,|oriented flip D i j|≤1 := by
  intro i j
  cases flip
  · exact h i j
  · simpa only [oriented,ite_true,abs_neg] using h j i

theorem twice_unit (D : Coeff) (h : ∀ i j,|D i j|≤1) (i : Fin 36) (j : I) : |twice D i j|≤1 := by
  obtain ⟨u,rfl⟩ := (finSumFinEquiv (m:=18) (n:=18)).surjective i
  cases u <;> simpa only [twice,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr] using flip_unit D h true _ j

theorem single_kernel (D : Coeff) (x y : I → ZMod p) : kernel D x y=channelH D x y := rfl

theorem flip_kernel (h3 : p%4=3) (D : Coeff) (x y : I → ZMod p) :
    kernel (oriented true D) x y=channelH D y x := by
  have dis : (∀ i j,x i≠y j) ↔ (∀ j i,y j≠x i) := ⟨fun h j i => (h i j).symm,fun h i j => (h j i).symm⟩
  have term (i j : I) : cross (oriented true D) x y i j=cross D y x j i := by
    have v : chiRe (x i-y j)= -chiRe (y j-x i) :=
      (congrArg (fun z : ZMod p => chiRe z) (by abel : x i-y j= -(y j-x i))).trans
        (chiRe_neg (p:=p) (by omega) h3 _)
    simp only [cross,oriented,ite_true,Rat.cast_neg,v]
    ring
  rw [←single_kernel]
  unfold kernel
  have prod : (∏ i,∏ j,cross (oriented true D) x y i j)=∏ j,∏ i,cross D y x j i := by
    simp only [term]
    exact prod_comm
  simp only [dis,prod]

theorem double_kernel (h3 : p%4=3) (D : Coeff) (z t x : I → ZMod p) :
    kernel (twice D) (pack z t) x=channelH D x z * channelH D x t := by
  rw [←flip_kernel h3,←flip_kernel h3]
  have dis : (∀ i j,pack z t i ≠ x j) ↔ (∀ i j,z i ≠ x j) ∧ (∀ i j,t i ≠ x j) := by
    constructor
    · intro h
      exact ⟨fun i j => by simpa only [pack_left] using h (left i) j,
        fun i j => by simpa only [pack_right] using h (right 18 i) j⟩
    · rintro ⟨hz,ht⟩ i j
      obtain ⟨u,rfl⟩ := (finSumFinEquiv (m:=18) (n:=18)).surjective i
      cases u with
      | inl i => exact (pack_left z t i) ▸ hz i j
      | inr i => exact (pack_right z t i) ▸ ht i j
  have L (i j : I) : cross (twice D) (pack z t) x (left i) j=cross (oriented true D) z x i j := by
    simp only [cross,twice,finSumFinEquiv_symm_apply_castAdd,Sum.elim_inl,pack_left]
  have R (i j : I) : cross (twice D) (pack z t) x (right 18 i) j=cross (oriented true D) t x i j := by
    simp only [cross,twice,finSumFinEquiv_symm_apply_natAdd,Sum.elim_inr,pack_right]
  unfold kernel
  rw [Fin.prod_univ_add (a:=18) (b:=18)]
  simp only [L,R,dis]
  by_cases hz : ∀ i j,z i ≠ x j <;> by_cases ht : ∀ i j,t i ≠ x j <;> simp [hz,ht]

theorem component_unit : ∀ v a i j, |component v a i j| ≤ 1 := by decide +kernel

end Sarkozy.RecordInduction.UpperRepair.DenseMerge.Insertion.External
