module

public import Supplement.SelectedMiddleL20TiltRowData
public import Supplement.SelectedMiddleL20MidpointScalars

/-! The six exact rational upper comparisons for the individual tilted
chamber rows from the direct ordered-pair row calculation. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Positive
open Tilt.Resummed (piece coefficient Q radius)
open SelectedPrice (weightMass)
open Completions.Midpoint (amplitude)

def rowCoefficient {K : Type*} [Field K] (q r t : K) :=
  ((1+t^2)*(amplitude r/(1-23*r))+(2*t*(1609476/1000000+1070*r)+1522*t^2*r)/(1-70*q))/weightMass q t

def centeredCoefficient {K : Type*} [Field K] (q r t : K) :=
  ((1+t^2)*17+2*t*258+1522*t^2*r)/((1-70*q)*weightMass q t)

def positivePrice (j : Fin 6) :=
  let t := coefficient j
  let r := radius j
  let q := Q j
  rowCoefficient q r t^2/(1-r*centeredCoefficient q r t)

theorem checks : ∀ j : Fin 6,
    0 ≤ coefficient j ∧ 0 ≤ Q j ∧ 0 ≤ radius j ∧ radius j ≤ 1/4096 ∧
    0 < 1-23*radius j ∧ 0 < 1-70*Q j ∧ 0 < weightMass (Q j) (coefficient j) ∧
    0 ≤ centeredCoefficient (Q j) (radius j) (coefficient j) ∧
    radius j*centeredCoefficient (Q j) (radius j) (coefficient j)<1 ∧
    positivePrice j ≤ (params (piece j) .chamber).B := by decide +kernel

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Positive
