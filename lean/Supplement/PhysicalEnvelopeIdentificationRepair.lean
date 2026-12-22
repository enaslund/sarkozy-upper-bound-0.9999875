module

public import Supplement.PhysicalEnvelopeIdentificationSchedule
public import Sarkozy.UpperRepair.Nonempty

/-! The raw twelve-query tail graph and its emitted law at each changed
two-layer record. The half-support statement precedes the one-way
correction that restores the actual two old half marginals. -/

@[expose] public section

namespace Sarkozy.RecordInduction.TailIdentification
open Finset Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.Labellings Sarkozy.F7Repair
  Sarkozy.UpperComparison Sarkozy.PartVRecords Sarkozy.TailPrices

section Graph

variable (t : PType × PType) (φ : t.1.Pat × t.2.Pat)

noncomputable abbrev projectedQueries := twelvePairs (t.1.pat φ.1) (t.2.pat φ.2)

noncomputable abbrev rawGraph := newGraph t.1.field t.2.field (projectedQueries t φ)

/-- Each scheduled physical slot pair is a cross edge of the graph after
emission, including the second row of six queries. -/
theorem projected_query_edge (b : Bool) (v : ZMod 6) :
    (upEmission (t.1.pat φ.1) (t.2.pat φ.2) (paperSource b v),
     upEmission (t.1.pat φ.1) (t.2.pat φ.2) (paperTarget b v)) ∈ (rawGraph t φ).E := by
  apply (mem_newEdges _ _ _ _).mpr
  refine Or.inr ⟨_,mem_image.mpr ⟨(leftChamber b,v),mem_product.mpr ⟨?_,mem_univ _⟩,rfl⟩,rfl⟩
  cases b <;> simp [leftChamber]

theorem projected_count_le : (projectedQueries t φ).card ≤ 12 := by
  unfold projectedQueries twelvePairs
  exact card_image_le.trans (by decide +kernel)

private theorem changed_degree
    (hc : paperFate (true,⟨t,φ⟩) = .changed) : stateDeg t = 2 ∨ stateDeg t = 3 := by
  unfold paperFate at hc
  split at hc
  · cases hc
  · split at hc
    · rename_i h
      exact h.2
    · cases hc

private theorem same_layer_degree (h : stateDeg t = 2 ∨ stateDeg t = 3)
    (v : t.1.field.Obj × t.2.field.Obj × Fin 2) :
    (univ.filter fun u => u.2.2 = v.2.2 ∧
      (twoLayerEdge t.1.field.rel t.2.field.rel u v = true ∨
       twoLayerEdge t.1.field.rel t.2.field.rel v u = true)).card ≤ 8 := by
  obtain ⟨t₀,t₁⟩ := t
  cases t₀ <;> cases t₁ <;> simp [stateDeg,PType.deg] at h <;>
    revert v <;> simp only [PType.field,FType.rel] <;>
    unfold twoLayerEdge <;> decide +kernel

private theorem degree_from_parts (f₀ f₁ : FType) (Q : Finset ((f₀.Obj × f₁.Obj) × (f₀.Obj × f₁.Obj)))
    (hQ : Q.card ≤ 12) (v : f₀.Obj × f₁.Obj × Fin 2)
    (hsame : (univ.filter fun u => u.2.2 = v.2.2 ∧
      (twoLayerEdge f₀.rel f₁.rel u v = true ∨ twoLayerEdge f₀.rel f₁.rel v u = true)).card ≤ 8) :
    nbrCount (newGraph f₀ f₁ Q) univ v ≤ 20 := by
  classical
  unfold nbrCount
  set S := univ.filter fun u : f₀.Obj × f₁.Obj × Fin 2 => u.2.2 = v.2.2 ∧
    (twoLayerEdge f₀.rel f₁.rel u v = true ∨ twoLayerEdge f₀.rel f₁.rel v u = true) with hS
  set g : (f₀.Obj × f₁.Obj) × (f₀.Obj × f₁.Obj) → f₀.Obj × f₁.Obj × Fin 2 := fun q =>
    if v.2.2 = 1 then (q.1.1, q.1.2, 0) else (q.2.1, q.2.2, 1) with hg
  have hsub : (univ.filter fun u => (u, v) ∈ (newGraph f₀ f₁ Q).E ∨
      (v, u) ∈ (newGraph f₀ f₁ Q).E) ⊆ S ∪ Q.image g := by
    intro u hu
    rw [mem_filter] at hu
    rcases hu.2 with h | h
    · rcases (mem_newEdges f₀ f₁ Q _).mp h with ⟨he, hl⟩ | ⟨q, hq, hqe⟩
      · simp only [fieldGraph, mem_twoLayerGraph] at he
        exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hl, Or.inl he⟩)
      · simp only [crossEdge, Prod.mk.injEq] at hqe
        obtain ⟨h1, h2⟩ := hqe
        refine mem_union_right _ (mem_image.mpr ⟨q, hq, ?_⟩)
        subst h1 h2
        simp [hg]
    · rcases (mem_newEdges f₀ f₁ Q _).mp h with ⟨he, hl⟩ | ⟨q, hq, hqe⟩
      · simp only [fieldGraph, mem_twoLayerGraph] at he
        exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hl.symm, Or.inr he⟩)
      · simp only [crossEdge, Prod.mk.injEq] at hqe
        obtain ⟨h1, h2⟩ := hqe
        refine mem_union_right _ (mem_image.mpr ⟨q, hq, ?_⟩)
        subst h1 h2
        simp [hg]
  calc _ ≤ (S ∪ Q.image g).card := card_le_card hsub
    _ ≤ S.card + (Q.image g).card := card_union_le _ _
    _ ≤ 8 + 12 := add_le_add hsame (card_image_le.trans hQ)


/-- Eight neighbours in the same layer and at most twelve from the
projected queries suffice at each of the 94 changed records. -/
theorem raw_degree (hc : paperFate (true,⟨t,φ⟩) = .changed) (v) :
    nbrCount (rawGraph t φ) univ v ≤ 20 :=
  degree_from_parts _ _ _ (projected_count_le t φ) v (same_layer_degree t (changed_degree t φ hc) v)

variable {p : ℕ} [Fact p.Prime]
variable (hW : WeilBound (ZMod p)) (hp : (81*10^12 : ℝ) ≤ p)
variable (hc : paperFate (true,⟨t,φ⟩) = .changed)

include hW hp hc in
/-- All 94 graphs have injective strict-square labellings under Weil,
including in residue class one. -/
theorem raw_nonempty : (injLabellings (ZMod p) (rawGraph t φ)).Nonempty := by
  apply injLabellings_nonempty_of_degree hW _ (raw_degree t φ hc)
  apply threshold_twenty (by simpa only [ZMod.card] using hp) (Nat.cast_nonneg _)
  exact card_fieldVertices_le _ _ (by simp)

noncomputable abbrev rawLaw := graphLaw (rawGraph t φ) (raw_nonempty t φ hW hp hc)

noncomputable abbrev rawEmission := emit (rawLaw t φ hW hp hc) (upEmission (t.1.pat φ.1) (t.2.pat φ.2))

theorem raw_accepts (z : Slot → ZMod p) (hz : (rawEmission t φ hW hp hc).weight z ≠ 0)
    (b : Bool) (v : ZMod 6) :
    quadraticChar (ZMod p) (z (paperTarget b v) - z (paperSource b v)) = 1 := by
  obtain ⟨y,hy,rfl⟩ := emit_support _ _ hz
  exact (graphLaw_support _ _ hy).2 _ (projected_query_edge t φ b v) (mem_univ _) (mem_univ _)

theorem raw_layers_supported (hne : TailNonempty p) :
    LayersSupported (rawLaw t φ hW hp hc) (tailHalf p hne t.1.field t.2.field) :=
  newGraph_layersSupported hne _ _ _ _

theorem raw_affine (α β : ZMod p) (hα : quadraticChar (ZMod p) α = 1) (y) :
    (rawLaw t φ hW hp hc).weight (fun w => α*y w + β) = (rawLaw t φ hW hp hc).weight y :=
  newGraph_affine _ _ _ _ α β hα y

variable {hne : TailNonempty p}

/-- This data is analytic. Its definition contains density, correlation
and positivity bounds for the actual raw pair law, with the old marginal
as target in each argument. -/
abbrev CorrectionData := OneWayData (pairLaw (rawLaw t φ hW hp hc) lay0 lay1)
  (oldHalf (tailOld p hne t)) (oldHalf (tailOld p hne t))

variable (D : CorrectionData t φ hW hp hc (hne:=hne))

/-- Once the analytic one-way estimates are available, both *old*
half marginals are achieved and all twelve query constraints survive. -/
theorem corrected_halves_and_queries :
    (∀ f, (repLaw D).expect (fun y => f (lay0 y)) = (oldHalf (tailOld p hne t)).expect f) ∧
    (∀ g, (repLaw D).expect (fun y => g (lay1 y)) = (oldHalf (tailOld p hne t)).expect g) ∧
    (∀ z, (emit (repLaw D) (upEmission (t.1.pat φ.1) (t.2.pat φ.2))).weight z ≠ 0 →
      ∀ b v, quadraticChar (ZMod p) (z (paperTarget b v) - z (paperSource b v)) = 1) := by
  refine ⟨repLaw_fst D,repLaw_snd D,?_⟩
  intro z hz b v
  obtain ⟨y,hy,rfl⟩ := emit_support _ _ hz
  exact (graphLaw_support _ _ (repLaw_support D hy)).2 _ (projected_query_edge t φ b v)
    (mem_univ _) (mem_univ _)

end Graph
end Sarkozy.RecordInduction.TailIdentification
