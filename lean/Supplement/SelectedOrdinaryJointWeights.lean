module

public import Supplement.SelectedOrdinaryJointOperator

/-! The coupled twelve-site forms use the same singleton normalization on both rows and
quadratic weight three on both sets of higher arms. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Joint
open Finset Sarkozy.JointRows Sarkozy.JointRows.StarOps
abbrev K := Bool × I
abbrev H := Bool × Finset I
def arm (T : Finset I) : ℤ := if T.card≤2 then 3 else 1
noncomputable abbrev aR (p : ℕ) [Fact p.Prime] (d : Bool) (i : I) (T : Finset I) : ℝ :=
  4*rowParityCoef (p:=p) (coeff d) i T*arm T
abbrev bR (d : Bool) (j : I) (T : Finset I) : ℝ := 4*coefB (coeff d) j T*arm T

def rowSet (q : Fin 3×Fin 3) : Finset K := univ ×ˢ active q.1 q.2
def armSet : Finset H := univ ×ˢ J
def edgeI (x y : K) : ℤ := 16*(if x.1=y.1 then matrix false x.2 y.2
  else if !x.1 then matrix true x.2 y.2 else -matrix true y.2 x.2)
def basis (x : K) (c : Bool) (j : I) : ℤ := if x.1=c then -matrix false x.2 j
  else if !x.1 then -matrix true x.2 j else matrix true j x.2
def armI (x : K) (s : H) : ℤ := 4*arm s.2*∏j∈s.2,basis x s.1 j
abbrev edgeR (x y : K) : ℝ := (edgeI x y:ℝ)
abbrev armR (x : K) (s : H) : ℝ := (armI x s:ℝ)

def principal (x : K) (c : Bool) : Finset I := univ.filter fun j=>basis x c j≠0
def commonArms (x y : K) (c : Bool) : Finset (Finset I) :=
  ((principal x c ∩ principal y c).powerset).filter fun T=>2≤T.card

def edgeGram (i j : K) : ℤ := ∑k,edgeI k i*edgeI k j
def armGram (i j : K) : ℤ := ∑c,∑T∈commonArms i j c,armI i (c,T)*armI j (c,T)

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Joint
