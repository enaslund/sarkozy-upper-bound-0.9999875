module

public import Supplement.FourCycleProjectionTable

/-! Nonsplit projectivities indexed by a moved quadratic basis element and a
nonidentity norm-one element. -/

@[expose] public section

namespace Sarkozy.DLK

variable (p : ℕ) [Fact p.Prime]

abbrev MovingBasis := {a : GaloisField p 2 // FiniteField.frobeniusAlgHom (ZMod p) (GaloisField p 2) a ≠ a}
abbrev NontrivialTorus := {s : NormOneTorus (ZMod p) (GaloisField p 2) // s ≠ 1}

variable {p} in
noncomputable def indexedNonsplit (z : MovingBasis p × NontrivialTorus p) : ProjectiveGroup p :=
  nonsplitClass z.1.val z.1.property z.2.val

end Sarkozy.DLK
