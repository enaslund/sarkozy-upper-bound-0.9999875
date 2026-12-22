module

public import Supplement.HistoricalFull.Block
public import Supplement.HistoricalColumns

/-! The unverified prefix of a historical forest can be checked against the
remaining mass and parity budgets after an independently verified suffix. -/

@[expose] public section

namespace Sarkozy.HistoricalFull

open Finset F3Kernel HistoricalForest HistoricalAssembly Extraction
open Supplement.AnchorPrice

def book (c : Cut) : Table := fun j i odd =>
  if odd then (entry c j (i.val+2)).oddSum else (entry c j (i.val+2)).evenSum

noncomputable def residual (c : Cut) (b : Block c) : Table := fun j i odd =>
  book c j i odd - b.prices j i odd

def restrictedEdges (G : Consts) (column : ℕ) := (decT G.ET).filter fun e => column ≤ e.2.val

/-- Every leaf in a suffix whose initial key is at least the column threshold
belongs to the restricted graph. Equality of the verified mass then gives all
nonstars on those columns, with the original half law. -/
theorem family_at_columns (c : Cut) (b : Block c) (column : ℕ)
    (hstart : (64*column)*2^25 ≤ b.first)
    (hmass : b.mass = nonstarMass (restrictedEdges (constants c) column)) :
    chunksFamily (constants c) b.chunks = nonstars (restrictedEdges (constants c) column) := by
  let G := constants c
  have hM : MatrixWord G.EM := by cases c <;> first | exact LL20_matrixWordM | exact LL22_matrixWordM
  have hT : G.WellFormedT := by cases c <;> first | exact LL20_wellFormedT | exact LL22_wellFormedT
  have hG : G.Coherent := by cases c <;> first | exact LL20_coherent | exact LL22_coherent
  let v := b.verified _ hstart
  apply eq_of_subset_of_card_le
  · intro S hS
    obtain ⟨k, hk, d, hd, hSd⟩ := chunksFamily_member_key hS
    obtain ⟨hs,hn⟩ := mem_nonstars.mp (classRoot_nonstars hT hd hSd)
    refine mem_nonstars.mpr ⟨fun a ha => mem_filter.mpr ⟨hs ha, ?_⟩, hn⟩
    have lower := chunksKeys_lower hT v.accepted k hk
    have key : 64*column ≤ k.shiftRight 25 := by
      change 64*column ≤ k >>> 25
      rw [Nat.shiftRight_eq_div_pow, Nat.le_div_iff_mul_le (by decide : 0 < 2^25)]
      exact lower
    have edge := key.trans (HistoricalColumns.first_le_member hT hd hSd ha)
    have hx := a.1.isLt
    unfold edgeRank at edge
    omega
  · rw [card_nonstars_eq_mass, ← chunks_mass_card hM hT hG v.accepted, v.mass_eq, hmass]

/-- An accepted prefix pays only the unused part of each integer budget.
Its final key must precede the verified suffix, and the two masses must add
to the full nonstar count. All conclusions refer to the concatenated forest. -/
theorem complete {c : Cut} (b : Block c) {mid mass : ℕ} {prior : List CertificateChunk}
    {prices : Table} (p : Verified c 0 mid mass prior prices) (ordered : mid ≤ b.first)
    (coverage : mass+b.mass = nonstarMass (decT (constants c).ET))
    (limit : ∀ j i odd, b.prices j i odd ≤ book c j i odd)
    (budget : ∀ j i odd, prices j i odd ≤ residual c b j i odd) :
    ChunksAccepted (constants c) 0 (prior++b.chunks) ∧ FullCoverage c (prior++b.chunks) ∧
    TotalsWithin c (chunksOutputs (constants c) 0 (prior++b.chunks)) := by
  let v := p.append (b.verified _ ordered)
  refine ⟨v.accepted, Or.inr (v.mass_eq.trans coverage), v.within ?_⟩
  intro j i
  have h (odd : Bool) : prices j i odd + b.prices j i odd ≤ book c j i odd := by
    have hh := budget j i odd
    have hl := limit j i odd
    unfold residual at hh
    omega
  exact ⟨h false, h true⟩

end Sarkozy.HistoricalFull
