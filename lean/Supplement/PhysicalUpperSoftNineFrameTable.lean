module

public import Supplement.PhysicalUpperSoftNineFrameRounding

/-! Integer tenths for evaluating the row sums on the actual small dictionary. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Frame
open Finset
open scoped symmDiff

def mixedTenth (i : I) (S : Finset I) : ℕ :=
  if i∈S then tenth (lead (S.card-1)) 0 else tenth 1 (S.card^2)

def joinedTenth (k : Fin 3) (S T : Finset I) : ℕ :=
  let D := S ∆ T
  tenth (lead D.card) (2^(degree k (pivot k D))-1)

def priceTenth (k : Fin 3) {D : Finset (Finset I)} : (I ⊕ D) → (I ⊕ D) → ℕ
  | .inl _,.inl _ => 11
  | .inl i,.inr S | .inr S,.inl i => mixedTenth i S.val
  | .inr S,.inr T => joinedTenth k S.val T.val

def rowTenth (k : Fin 3) (D : Finset (Finset I)) (a : I ⊕ D) : ℕ :=
  ∑ b : I ⊕ D,if a=b then 0 else priceTenth k a b

def frameSlope (k : Fin 3) : ℕ := ![122,133,54] k

end Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Frame
