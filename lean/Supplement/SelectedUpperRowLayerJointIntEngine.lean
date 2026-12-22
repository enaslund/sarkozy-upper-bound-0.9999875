module

public import Supplement.SelectedUpperRowLayerJointPotentialData

@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Joint.Certificate
open Finset Sarkozy.JointRows Sarkozy.SpectralC Sarkozy.SpectralD
open Sarkozy.RecordInduction.UpperRepair.Nine.Soft
open scoped ComplexConjugate ComplexOrder
set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev T4 := Vector (Vector ℤ 4) 4
def get4 (A : T4) (i j : Fin 4) : ℤ := A[i.val][j.val]


def integerGate (a b : Fin 3) (i j : Fin 4) : ℤ :=
  let e := active a b
  (if i=j then 1550124^2*10^26 else 0) -
  1550124*4000000000001*val T (e i) (e j)*10^10 -
  4000000000001^2*(10^12*val G2 (e i) (e j)+500004^2*val G3 (e i) (e j))

theorem gate_arithmetic (a b : Fin 3) (i j : Fin 4) :
    PSD.entry (gate a b) i j=(integerGate a b i j:ℚ)/(10^36:ℚ) := by
  by_cases e : i=j <;> simp [PSD.entry,gate,integerGate,k,kap,t,gram,w,e] <;> ring

theorem of_integer (Q : PSD.Table 4) (m b : T4) (d s t : ℤ) (d0 : 0<d) (s0 : 0<s)
    (h : ∀ i j,PSD.entry Q i j=(get4 m i j:ℚ)/(d:ℚ))
    (sym : ∀i j,get4 m i j=get4 m j i)
    (row : ∀i : Fin 4,∑j,|(if i=j then t else 0)-(s*get4 m i j-∑z,get4 b z i*get4 b z j)|≤t)
    (x : Fin 4→ℝ) : 0≤PSD.form Q x := by
  let z : Fin 4→Fin 4→ℤ := fun _ _=>0
  have hr (i j : Fin 4) : s*get4 m i j-gramReal (get4 b) z i j=s*get4 m j i-gramReal (get4 b) z j i := by
    rw [sym i j];congr 1;unfold gramReal;exact sum_congr rfl fun _ _=>by ring
  have hi (i j : Fin 4) : s*z i j-gramImag (get4 b) z i j= -(s*z j i-gramImag (get4 b) z j i) := by simp [z,gramImag]
  have hrow (i : Fin 4) := row i
  have pr := qform_nonneg_of_gaussian_factor (get4 m) z (get4 b) z s t s0 hr hi
    (fun i=>by simpa [z,gramReal,gramImag] using hrow i) (fun i=>(x i:ℂ))
  have eq : (qform (fun i j=>gaussian (get4 m i j) (z i j)) (fun i=>(x i:ℂ))).re=(d:ℝ)*PSD.form Q x := by
    simp only [qform,PSD.form,h,Rat.cast_div,Rat.cast_intCast,mul_sum,Complex.re_sum]
    refine sum_congr rfl fun i _=>sum_congr rfl fun j _=>?_
    simp [gaussian,z,Complex.mul_re,Complex.mul_im]
    field_simp [show (d:ℝ)≠0 by exact_mod_cast d0.ne']
  rw [eq] at pr
  exact nonneg_of_mul_nonneg_right pr (by exact_mod_cast d0)


end Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Joint.Certificate
