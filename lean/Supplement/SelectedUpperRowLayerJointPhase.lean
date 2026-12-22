module

public import Supplement.SelectedUpperRowLayerJointPotentialData

@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Joint.Certificate
open Finset Sarkozy.JointRows Sarkozy.SpectralC Sarkozy.SpectralD
open Sarkozy.RecordInduction.UpperRepair.Nine.Soft
open scoped ComplexConjugate ComplexOrder
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def imag (i j : Fin 12) : ℤ := -(1000000000 * val Z i j)
def facScale : ℤ := 100000000000000000000
def rRes (i j : Fin 12) : ℤ := facScale*val T i j-gramReal (val BR) (val BI) i j
def iRes (i j : Fin 12) : ℤ := facScale*imag i j-gramImag (val BR) (val BI) i j

theorem symm (i j : Fin 12) : val T i j=val T j i := (by decide +kernel : ∀ (i j : Fin 12),val T i j=val T j i) i j
theorem skew (i j : Fin 12) : imag i j= -imag j i := (by decide +kernel : ∀ (i j : Fin 12),imag i j= -imag j i) i j

private theorem residual_symm (i j : Fin 12) : rRes i j=rRes j i := by
  unfold rRes;rw [symm i j];congr 1
  unfold gramReal
  exact sum_congr rfl fun _ _=>by ring

private theorem residual_skew (i j : Fin 12) : iRes i j= -iRes j i := by
  unfold iRes
  rw [skew i j]
  have h : gramImag (val BR) (val BI) i j= -gramImag (val BR) (val BI) j i := by
    unfold gramImag
    rw [←sum_neg_distrib]
    exact sum_congr rfl fun _ _=>by ring
  rw [h];ring

def rowTerm (i j : Fin 12) : ℤ :=
  |(if i=j then facScale else 0)-rRes i j|+|iRes i j|
private theorem row_0 : ∑j,rowTerm 0 j≤facScale := by decide +kernel
private theorem row_1 : ∑j,rowTerm 1 j≤facScale := by decide +kernel
private theorem row_2 : ∑j,rowTerm 2 j≤facScale := by decide +kernel
private theorem row_3 : ∑j,rowTerm 3 j≤facScale := by decide +kernel
private theorem row_4 : ∑j,rowTerm 4 j≤facScale := by decide +kernel
private theorem row_5 : ∑j,rowTerm 5 j≤facScale := by decide +kernel
private theorem row_6 : ∑j,rowTerm 6 j≤facScale := by decide +kernel
private theorem row_7 : ∑j,rowTerm 7 j≤facScale := by decide +kernel
private theorem row_8 : ∑j,rowTerm 8 j≤facScale := by decide +kernel
private theorem row_9 : ∑j,rowTerm 9 j≤facScale := by decide +kernel
private theorem row_10 : ∑j,rowTerm 10 j≤facScale := by decide +kernel
private theorem row_11 : ∑j,rowTerm 11 j≤facScale := by decide +kernel

theorem phase (x : Fin 12→ℂ) : 0≤(qform (fun i j=>gaussian (val T i j) (imag i j)) x).re := by
  apply qform_nonneg_of_gaussian_factor (val T) imag (val BR) (val BI) facScale facScale (by decide) residual_symm residual_skew
  intro i
  change ∑j,rowTerm i j≤facScale
  fin_cases i <;> first | exact row_0 | exact row_1 | exact row_2 | exact row_3 | exact row_4 | exact row_5 | exact row_6 | exact row_7 | exact row_8 | exact row_9 | exact row_10 | exact row_11

end Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Joint.Certificate
