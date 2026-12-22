module

public import Supplement.PhysicalEnvelopeIdentificationTail

/-! The twelve physical tail queries of the manuscript’s equation `eq:upper-twelve`, before projection by the record
emissions. This computes the manuscript's retention schedule on both layers. -/
@[expose] public section

namespace Sarkozy.RecordInduction.TailIdentification

open Finset Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.Labellings Sarkozy.UpperComparison

def leftChamber (second : Bool) : ZMod 6 := if second then 5 else 0

def paperSource (second : Bool) (v : ZMod 6) : Slot := (leftChamber second,v,0)

def paperTarget (second : Bool) (v : ZMod 6) : Slot :=
  (chamberRotation (leftChamber second),chamberRotation v,1)

def acceptsTwelve : UpIdx → Prop
  | (true,⟨t,φ⟩) =>
    let read := upEmission (t.1.pat φ.1) (t.2.pat φ.2)
    ∀ b v, twoLayerEdge t.1.field.rel t.2.field.rel (read (paperSource b v)) (read (paperTarget b v)) = true
  | (false,⟨t,φ⟩) =>
    let read := upDiagEmission (t.1.pat φ.1) (t.2.pat φ.2)
    ∀ b v, twoLayerEdge t.1.field.rel t.2.field.rel (read (paperSource b v)) (read (paperTarget b v)) = true

instance (i : UpIdx) : Decidable (acceptsTwelve i) := by
  obtain ⟨k,⟨t,φ⟩⟩ := i
  cases k <;> unfold acceptsTwelve <;> infer_instance

def paperFate (i : UpIdx) : Fate :=
  if acceptsTwelve i then .kept
  else if i.1 = true ∧ (stateDeg i.2.1 = 2 ∨ stateDeg i.2.1 = 3) then .changed else .deleted

def extra (active alternative : Bool) : UpIdx := (active,⟨(.R,.L),(pattern alternative,())⟩)

/-- At precisely two two-layer records the physical six-query construction
keeps a record that the paper repairs. The folded companions are deleted. -/
theorem fate_eq : ∀ i : UpIdx, paperFate i =
    if i = extra true false ∨ i = extra true true then .changed
    else if i = extra false false ∨ i = extra false true then .deleted else upperFate i := by
  decide +kernel

theorem changed_count : (univ.filter fun i : UpIdx => paperFate i = .changed).card = 94 := by
  decide +kernel

theorem changed_degrees : (univ.filter fun i : UpIdx => paperFate i = .changed ∧ upperDeg i = 2).card = 30 ∧
    (univ.filter fun i : UpIdx => paperFate i = .changed ∧ upperDeg i = 3).card = 64 := by
  decide +kernel

/-- On the physical graph law, each edge-accepting record charges only
labellings satisfying all twelve quadratic queries. -/
theorem accepts_support {p : ℕ} [Fact p.Prime] (hne : TailNonempty p)
    (i : UpIdx) (ha : acceptsTwelve i) (z : Slot → ZMod p)
    (hz : (upComponent (tailFieldLaws p hne) i).weight z ≠ 0) :
    ∀ b v, quadraticChar (ZMod p) (z (paperTarget b v) - z (paperSource b v)) = 1 := by
  obtain ⟨active,⟨t,φ⟩⟩ := i
  cases active
  · let read := upDiagEmission (t.1.pat φ.1) (t.2.pat φ.2)
    change (emit (graphLaw (fieldGraph t.1.field t.2.field (Fin 1)) (hne.one _ _)) read).weight z ≠ 0 at hz
    obtain ⟨y,hy,rfl⟩ := emit_support _ _ hz
    have h := (graphLaw_support _ _ hy).2
    intro b v
    exact h (read (paperSource b v), read (paperTarget b v))
      ((mem_twoLayerEdges _ _ _).mpr (ha b v)) (mem_univ _) (mem_univ _)
  · let read := upEmission (t.1.pat φ.1) (t.2.pat φ.2)
    change (emit (graphLaw (fieldGraph t.1.field t.2.field (Fin 2)) (hne.two _ _)) read).weight z ≠ 0 at hz
    obtain ⟨y,hy,rfl⟩ := emit_support _ _ hz
    have h := (graphLaw_support _ _ hy).2
    intro b v
    exact h (read (paperSource b v), read (paperTarget b v))
      ((mem_twoLayerEdges _ _ _).mpr (ha b v)) (mem_univ _) (mem_univ _)

/-- The distinction between the two schedules persists on product tests
after all six-query records have been mixed. -/
theorem product_test_of_twelve_support {p : ℕ} [Fact p.Prime]
    (hW : WeilBound (ZMod p)) (hp : (81*10^12 : ℝ) ≤ p) (hp3 : p%4=3)
    {hne : TailNonempty p} (R : Sarkozy.TailPrices.TailRecordInputs p hne)
    (L : FiniteLaw (Slot → ZMod p))
    (hL : ∀ z, L.weight z ≠ 0 → ∀ b v,
      quadraticChar (ZMod p) (z (paperTarget b v) - z (paperSource b v)) = 1) :
    ∃ f : Slot → ZMod p → ℝ, (∀ v x, f v x = 0 ∨ f v x = 1) ∧
      0 < R.rest.law.expect (fun z => ∏ v, f v (z v)) ∧
      L.expect (fun z => ∏ v, f v (z v)) = 0 :=
  mixture_product_counterexample hW hp hp3 R L (fun z hz => hL z hz true 0)

end Sarkozy.RecordInduction.TailIdentification
