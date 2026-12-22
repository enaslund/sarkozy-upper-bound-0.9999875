module

public import Supplement.SelectedMiddleL20TiltActiveCubic

/-! Exact affine dependence of the physical eighteen-coordinate Fourier form
on the interpolation parameter. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.LinearChamber.ActiveFrame
open Finset Sarkozy.L20Cap Sarkozy.Labellings Sarkozy.SpectralC Sarkozy.SpectralD
open Sarkozy.PositiveRoots
open scoped ComplexConjugate

private theorem matrix_affine (l : ℝ) (a b : Both) :
    realMatrix l a b=realMatrix 0 a b+l*(realMatrix 1 a b-realMatrix 0 a b) ∧
    imagMatrix l a b=imagMatrix 0 a b+l*(imagMatrix 1 a b-imagMatrix 0 a b) := by
  unfold realMatrix imagMatrix Mlam
  simp [Complex.mul_re,Complex.mul_im]
  constructor <;> ring

private theorem sum_affine {I : Type*} [Fintype I] (l : ℂ) (a b c : I→ℂ)
    (h : ∀ i,a i=b i+l*(c i-b i)) :
    (∑ i,a i)=(∑ i,b i)+l*((∑ i,c i)-(∑ i,b i)) := by
  simp_rw [h,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]

variable {p : ℕ} [Fact p.Prime]

theorem block_affine (l : ℝ) (u v : Both→ZMod p→ℂ) :
    StarMatrix.blockForm (realMatrix l) (imagMatrix l) u v=
      StarMatrix.blockForm (realMatrix 0) (imagMatrix 0) u v+(l:ℂ)*
        (StarMatrix.blockForm (realMatrix 1) (imagMatrix 1) u v-
          StarMatrix.blockForm (realMatrix 0) (imagMatrix 0) u v) := by
  unfold StarMatrix.blockForm
  apply sum_affine
  intro i
  apply sum_affine
  intro j
  unfold Sarkozy.SpectralC.ip
  have e := matrix_affine l i j
  rw [e.1,e.2]
  push_cast
  rw [←mul_sub]
  rw [show ∀ (a b c : ℂ),a*b+(l:ℂ)*(a*c)=a*(b+l*c) from fun a b c=>by ring]
  congr 1
  apply sum_affine
  intro x
  ring

theorem module_affine (hne : (injLabellings (ZMod p) G6).Nonempty) (l : ℝ)
    (u : CoreT (ZMod p)→ℝ) (v : PairT (ZMod p)→ℝ) :
    moduleForm hne l u v=moduleForm hne 0 u v+l*(moduleForm hne 1 u v-moduleForm hne 0 u v) := by
  unfold moduleForm
  rw [block_affine l]
  simp [Complex.mul_re]
  ring

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.LinearChamber.ActiveFrame
