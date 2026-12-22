module

public import Supplement.SelectedMiddleL20TiltNormalizer

/-! The six interpolation witnesses and outward-rounded softened prices from
the retained pair-square calculations (physical_pair_interpolation.py).
The final rational check uses the published chamber coefficient in each row. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.SelectedPrice
open Tilt.Resummed (piece coefficient Q radius)

def mixing : Fin 6 → ℚ := ![1/8,1021/8192,1455/16384,1/256,3851/65536,1]
def soft : Fin 6 → ℚ := ![845969497534/10^12,1016698736325/10^12,1167438108365/10^12,
  3618831269448/10^12,5129090016427/10^12,10789524528653/10^12]

def old {K : Type*} [Field K] (q r : K) := (5477225576/1000000000:K)+4*r+64000*q
def weightMass {K : Type*} [Field K] (q t : K) := 1+t^2-(152*t^2+145*t)*q
def deleted {K : Type*} [Field K] (q r τ t : K) :=
  (τ+2*t*(2+r)+t^2*(2+r)^2)*(96+5240*r)*r+(192+4700*r)*(2*t*q+t^2*r)

def coefficientPrice (j : Fin 6) :=
  let q := Q j
  let r := radius j
  let t := coefficient j
  let τ := mixing j
  ((1-τ)*old q r+(soft j/(1-9*q)+deleted q r τ t)/(1-70*q))/weightMass q t

theorem checks : ∀ j : Fin 6, 0 ≤ mixing j ∧ mixing j ≤ 1 ∧ 0 ≤ soft j ∧
    0 < 1-9*Q j ∧ 0 < 1-70*Q j ∧ 0 < weightMass (Q j) (coefficient j) ∧
    coefficientPrice j ≤ (params (piece j) .chamber).g := by decide +kernel

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.SelectedPrice
