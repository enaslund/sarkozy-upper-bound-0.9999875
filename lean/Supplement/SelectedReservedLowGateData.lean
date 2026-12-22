module

public import Supplement.SelectedUpperRowLayerJointReservedTail

/-! Rational four-coordinate Schur gates at leading price 14.505. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Joint.Certificate.Low
open Finset Matrix Sarkozy.JointRows Sarkozy.JointRows.StarOps Sarkozy.SpectralC Sarkozy.SpectralD
open Sarkozy.RecordInduction.UpperRepair.Nine.Soft
open scoped ComplexConjugate ComplexOrder

def k : ℚ := 14505/1000
def w2 : ℚ := 793/1000
def gram (i j : Fin 12) : ℚ := w2^2*(val G2 i j:ℚ)+w^2*(val G3 i j:ℚ)
def gate (a b : Fin 3) : PSD.Table 4 :=
  Vector.ofFn fun i=>Vector.ofFn fun j=>
    let e := active a b
    (if i=j then k^2 else 0) - k*kap*t (e i) (e j) - kap^2*gram (e i) (e j)


def integerGate (a b : Fin 3) (i j : Fin 4) : ℤ :=
  let e := active a b
  (if i=j then 14505^2*10^30 else 0) -
  14505*4000000000001*val T (e i) (e j)*10^12 -
  4000000000001^2*(793^2*10^6*val G2 (e i) (e j)+500004^2*val G3 (e i) (e j))

theorem gate_arithmetic (a b : Fin 3) (i j : Fin 4) :
    PSD.entry (gate a b) i j=(integerGate a b i j:ℚ)/(10^36:ℚ) := by
  by_cases e : i=j <;> simp [PSD.entry,gate,integerGate,k,kap,t,gram,w,w2,e] <;> ring

end Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Joint.Certificate.Low
