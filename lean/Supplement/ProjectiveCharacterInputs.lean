module

public import Supplement.NonsplitCounting

/-! The class formula of §15 holds on the actual projective group. Only the
cuspidal character data and the spanning of the ordered-pair module are inputs. -/

@[expose] public section

namespace Sarkozy.DLK
open Representation Sarkozy.Target

/-- The normalized counts of the four types of conjugacy classes in PGL₂. -/
theorem projective_class_count {p : ℕ} [Fact p.Prime] (α : GaloisField p 2)
    (ha : FiniteField.frobeniusAlgHom (ZMod p) (GaloisField p 2) α ≠ α) : ClassCount α ha :=
  (nonsplitCount α ha).toClassCount

structure CuspidalSpanningData (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) extends CuspidalData p hp2 where
  spans : Submodule.span ℂ {v : PairSpace p | Elementary p v ∨
    ∃ (c : Series p) (f : IntertwiningMap (toCuspidalData.remaining.rep c) (pairRep p))
      (x : Fin c.degree → ℂ), f x = v} = ⊤

def CuspidalSpanning : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2), Nonempty (CuspidalSpanningData p hp2)

theorem CuspidalSpanning.toTables (h : CuspidalSpanning) : CuspidalProjectiveTables := by
  intro p hp hp2
  obtain ⟨T⟩ := h p hp2
  exact ⟨⟨T.toCuspidalData, projective_class_count _ _, T.spans⟩⟩

end Sarkozy.DLK
