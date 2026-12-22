module

public import Sarkozy.MiddlePrimeInputs.Orders
public import Sarkozy.SpectralD.CxNonstar

/-! Sixty-six matching classes for the physical L21 layer cut. Edges are
numbered by column and then by row. Present and absent masks describe the
entire interval of character monomials assigned to a class. -/
@[expose] public section

namespace Sarkozy.RecordInduction.MiddleRoot.L21

open Finset Sarkozy.MiddleCertificates Sarkozy.MiddlePrimeInputs Sarkozy.Extraction Sarkozy.ExtractionK Sarkozy.Labellings

noncomputable abbrev cut := MidCut.l21.data
abbrev Half := MidCut.l21.data.cut.Half
abbrev Edge := Half × Half
noncomputable abbrev v (i : Fin 6) : Half := halfAt21 i

def edgeCode : Fin 12 → Fin 6 × Fin 6 :=
  ![(2,0),(4,0),(3,1),(5,1),(0,2),(4,2),(1,3),(5,3),(0,4),(2,4),(1,5),(3,5)]

noncomputable def edge (i : Fin 12) : Edge := (v (edgeCode i).1,v (edgeCode i).2)

structure Row where
  present : ℕ
  absent : ℕ
  first : Fin 12
  second : Fin 12
  leftCover : ℕ
  rightCover : ℕ
  exponent : ℕ
  cost : ℕ

def row : Fin 66 → Row :=
  ![⟨5, 0, 2, 0, 48, 60, 10, 64⟩,
    ⟨6, 1, 2, 1, 32, 60, 8, 62⟩,
    ⟨9, 4, 0, 3, 16, 60, 8, 62⟩,
    ⟨10, 5, 1, 3, 0, 60, 6, 60⟩,
    ⟨17, 12, 4, 0, 18, 56, 10, 40⟩,
    ⟨18, 45, 4, 1, 2, 56, 5, 44⟩,
    ⟨20, 3, 2, 4, 48, 56, 9, 50⟩,
    ⟨24, 7, 4, 3, 16, 56, 7, 48⟩,
    ⟨33, 30, 0, 5, 2, 56, 5, 44⟩,
    ⟨35, 28, 0, 5, 2, 56, 5, 44⟩,
    ⟨36, 19, 2, 5, 32, 56, 6, 52⟩,
    ⟨40, 23, 3, 5, 0, 56, 4, 50⟩,
    ⟨50, 13, 4, 1, 2, 56, 5, 44⟩,
    ⟨65, 60, 0, 6, 48, 48, 8, 36⟩,
    ⟨66, 29, 1, 6, 32, 52, 7, 39⟩,
    ⟨68, 51, 2, 6, 37, 48, 10, 28⟩,
    ⟨72, 183, 6, 3, 5, 48, 5, 32⟩,
    ⟨80, 15, 4, 6, 48, 48, 8, 36⟩,
    ⟨96, 31, 6, 5, 32, 48, 5, 38⟩,
    ⟨129, 124, 7, 0, 16, 48, 5, 38⟩,
    ⟨130, 93, 7, 1, 0, 52, 4, 41⟩,
    ⟨132, 123, 2, 7, 5, 48, 5, 32⟩,
    ⟨140, 115, 2, 7, 5, 48, 5, 32⟩,
    ⟨144, 79, 7, 4, 16, 48, 5, 38⟩,
    ⟨160, 95, 7, 5, 0, 48, 2, 40⟩,
    ⟨200, 55, 6, 3, 5, 48, 5, 32⟩,
    ⟨257, 764, 0, 8, 26, 32, 5, 26⟩,
    ⟨258, 221, 1, 8, 14, 36, 8, 24⟩,
    ⟨260, 243, 2, 8, 36, 32, 6, 30⟩,
    ⟨264, 119, 8, 3, 4, 40, 5, 33⟩,
    ⟨288, 223, 8, 5, 14, 32, 5, 26⟩,
    ⟨304, 3791, 8, 5, 0, 0, 2, 22⟩,
    ⟨320, 63, 6, 8, 36, 32, 6, 30⟩,
    ⟨384, 127, 7, 8, 4, 32, 3, 32⟩,
    ⟨514, 477, 9, 1, 10, 36, 5, 26⟩,
    ⟨515, 3580, 9, 1, 0, 0, 2, 22⟩,
    ⟨516, 499, 2, 9, 32, 32, 4, 30⟩,
    ⟨520, 375, 9, 3, 0, 40, 3, 33⟩,
    ⟨528, 463, 4, 9, 26, 32, 5, 26⟩,
    ⟨544, 479, 9, 5, 10, 32, 2, 28⟩,
    ⟨576, 319, 9, 6, 32, 32, 4, 30⟩,
    ⟨640, 383, 7, 9, 0, 32, 1, 32⟩,
    ⟨769, 252, 0, 8, 26, 32, 5, 26⟩,
    ⟨784, 207, 4, 9, 26, 32, 5, 26⟩,
    ⟨1025, 508, 0, 10, 24, 16, 6, 24⟩,
    ⟨1026, 989, 1, 10, 8, 4, 4, 24⟩,
    ⟨1028, 3059, 2, 10, 32, 0, 5, 20⟩,
    ⟨1032, 887, 3, 10, 8, 8, 8, 18⟩,
    ⟨1040, 719, 4, 10, 24, 16, 6, 24⟩,
    ⟨1056, 991, 5, 10, 8, 0, 2, 24⟩,
    ⟨1152, 895, 7, 10, 8, 0, 5, 20⟩,
    ⟨1216, 2879, 7, 10, 0, 0, 2, 22⟩,
    ⟨1280, 255, 8, 10, 12, 0, 4, 24⟩,
    ⟨1536, 511, 9, 10, 8, 0, 2, 24⟩,
    ⟨2049, 1532, 0, 11, 16, 16, 4, 24⟩,
    ⟨2050, 2013, 1, 11, 0, 4, 2, 24⟩,
    ⟨2056, 1911, 3, 11, 0, 8, 5, 20⟩,
    ⟨2060, 2035, 3, 11, 0, 0, 2, 22⟩,
    ⟨2064, 1743, 4, 11, 16, 16, 4, 24⟩,
    ⟨2080, 2015, 11, 5, 0, 0, 0, 24⟩,
    ⟨2112, 1855, 6, 11, 32, 0, 5, 20⟩,
    ⟨2176, 1919, 7, 11, 0, 0, 2, 22⟩,
    ⟨2304, 1279, 8, 11, 4, 0, 2, 24⟩,
    ⟨2560, 1535, 9, 11, 0, 0, 0, 24⟩,
    ⟨3076, 1011, 2, 10, 32, 0, 5, 20⟩,
    ⟨3136, 831, 6, 11, 32, 0, 5, 20⟩]

def indices (n : ℕ) (b : ℕ) : Finset (Fin n) := univ.filter fun i => b.testBit i.val

noncomputable def edgeSet (b : ℕ) : Finset Edge := (indices 12 b).image edge
noncomputable def vertexSet (b : ℕ) : Finset Half := (indices 6 b).image v

noncomputable abbrev P (i : Fin 66) := edgeSet (row i).present
noncomputable abbrev A (i : Fin 66) := edgeSet (row i).absent
noncomputable abbrev X (i : Fin 66) := vertexSet (row i).leftCover
noncomputable abbrev Z (i : Fin 66) := vertexSet (row i).rightCover
noncomputable abbrev witness (i : Fin 66) : Fin 2 → Edge := ![edge (row i).first,edge (row i).second]
noncomputable abbrev free (i : Fin 66) := cut.crossPairs \ (P i ∪ A i)

theorem physical_edges : cut.crossPairs = univ.image edge := by decide +kernel

end Sarkozy.RecordInduction.MiddleRoot.L21
