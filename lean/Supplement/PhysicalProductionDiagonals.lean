module

public import Supplement.PhysicalEnvelopeIdentificationTailAtom
public import Sarkozy.EnvelopeEnergiesPaper.MiddleFolds

/-! Mixed moments for the reserved diagonals of the actual two-coordinate records. -/
@[expose] public section

namespace Sarkozy.RecordInduction.Production

open Finset Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.Labellings Sarkozy.TheoremC
  Sarkozy.UpperComparison Sarkozy.RecordExpansion Sarkozy.EnvelopeEnergiesPaper
  Sarkozy.Comparison Sarkozy.TailPrices Sarkozy.ComparisonLawPaper
  Sarkozy.RecordInduction.TailIdentification

/-- The pair of field objects read in the two chamber coordinates. -/
def objectPair (t : PType × PType) (φ : t.1.Pat × t.2.Pat) (v : Slot) :
    t.1.field.Obj × t.2.field.Obj := (t.1.pat φ.1 v.1, t.2.pat φ.2 v.2.1)

set_option maxHeartbeats 6000000 in
/-- Each positive-degree nonconstant pattern has two field objects that each
occupy at least four of the 72 physical slots on the reserved diagonal. -/
theorem two_repeated_objects : ∀ t : PType × PType, t ≠ (.L,.L) → t ≠ (.C,.C) →
    ∀ φ : t.1.Pat × t.2.Pat, ∃ i j : t.1.field.Obj × t.2.field.Obj, i ≠ j ∧
      4 ≤ (univ.filter fun v : Slot => objectPair t φ v = i).card ∧
      4 ≤ (univ.filter fun v : Slot => objectPair t φ v = j).card := by
  decide +kernel

private theorem folded_chambers : ∀ v : Slot,
    (reservedCut.foldPlus v).1 = v.1 ∧ (reservedCut.foldPlus v).2.1 = v.2.1 ∧
      layerFin (reservedCut.foldPlus v).2.2 = 0 := by decide +kernel

/-- The folded emission reads the two chamber objects and the first layer
of the original injective field law. -/
def diagonalEmission {n : ℕ} [NeZero n] (t : PType × PType) (φ : t.1.Pat × t.2.Pat) (v : Slot) :
    t.1.field.Obj × t.2.field.Obj × Fin n := ((objectPair t φ v).1,(objectPair t φ v).2,0)

private theorem emission_test {n : ℕ} [NeZero n] (t : PType × PType) (φ : t.1.Pat × t.2.Pat)
    (v : Slot) (i : t.1.field.Obj × t.2.field.Obj) :
    diagonalEmission (n := n) t φ v = (i.1,i.2,0) ↔ objectPair t φ v = i := by
  simp [diagonalEmission, Prod.ext_iff]

/-- The same two distinct labels give the unit mixed L⁷⁰ estimate
for a single prime in a tail or upper block. -/
theorem graph_diagonal_L70 {p n : ℕ} [Fact p.Prime] [NeZero n] (hp : 64 ≤ p)
    (t : PType × PType) (φ : t.1.Pat × t.2.Pat)
    (hne : (injLabellings (ZMod p) (fieldGraph t.1.field t.2.field (Fin n))).Nonempty)
    (hL : t ≠ (.L,.L)) (hC : t ≠ (.C,.C)) :
    MixedLpBound (emit (graphLaw _ hne) (diagonalEmission t φ)) 70 1 := by
  obtain ⟨i,j,hij,hi,hj⟩ := two_repeated_objects t hL hC φ
  have hne' : (i.1,i.2,(0 : Fin n)) ≠ (j.1,j.2,0) := fun h =>
    hij (congrArg (fun x : t.1.field.Obj × t.2.field.Obj × Fin n => (x.1,x.2.1)) h)
  have cnt (k : t.1.field.Obj × t.2.field.Obj) :
      (univ.filter fun v : Slot => diagonalEmission (n := n) t φ v = (k.1,k.2,0)).card =
      (univ.filter fun v : Slot => objectPair t φ v = k).card := by simp_rw [emission_test]
  have h := graphLaw_two_labels (by omega) (by exact_mod_cast hp) _ hne (diagonalEmission t φ)
    hne' (by decide : 0 < 4) ((cnt i).symm ▸ hi) ((cnt j).symm ▸ hj)
  norm_num at h
  exact h

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The physical diagonal of any upper or tail record, sampling the original graph law. -/
noncomputable def recordDiagonal (F : UpperFieldLaws X) : UpIdx → FiniteLaw (Slot → X)
  | (true,⟨t,φ⟩) => emit (F.two t.1.field t.2.field) (diagonalEmission t φ)
  | (false,⟨t,φ⟩) => emit (F.one t.1.field t.2.field) (diagonalEmission t φ)

theorem diagonal_eq_record (F : UpperFieldLaws X) (i : UpIdx) :
    reservedCut.diagonalLaw (plusMarginal reservedCut (upComponent F i).weight) =
      signedIntegral (recordDiagonal F i).weight := by
  have hm : plusMarginal reservedCut (upComponent F i).weight =
      halfMarginalPlus reservedCut (signedIntegral (upComponent F i).weight) := by
    funext x
    simp [plusMarginal,halfMarginalPlus,signedIntegral,mul_ite]
  rw [hm]
  rcases i with ⟨b,⟨t,φ⟩⟩
  cases b <;> rw [upComponent,diagonalLaw_halfMarginalPlus_emit]
  · apply congrArg (fun σ => signedIntegral (emit (F.one t.1.field t.2.field) σ).weight)
    funext v
    simp only [upDiagEmission,diagonalEmission,objectPair,(folded_chambers v).1,
      (folded_chambers v).2.1]
  · apply congrArg (fun σ => signedIntegral (emit (F.two t.1.field t.2.field) σ).weight)
    funext v
    simp only [upEmission,diagonalEmission,objectPair,(folded_chambers v).1,
      (folded_chambers v).2.1,(folded_chambers v).2.2]

variable {p : ℕ} [Fact p.Prime] (hne : TailNonempty p)

/-- The actual probability law whose integral is the per-record envelope in the tail atom. -/
noncomputable abbrev diagonalLaw := recordDiagonal (tailFieldLaws p hne)

theorem tailEnv_eq_diagonalLaw (i : UpIdx) :
    tailEnv p hne i = signedIntegral (diagonalLaw hne i).weight :=
  diagonal_eq_record _ _

theorem diagonalLaw_L70 (hp : 64 ≤ p) (i : UpIdx)
    (hL : i.2.1 ≠ (.L,.L)) (hC : i.2.1 ≠ (.C,.C)) :
    MixedLpBound (diagonalLaw hne i) 70 1 := by
  rcases i with ⟨b,⟨t,φ⟩⟩
  cases b
  · exact graph_diagonal_L70 hp t φ (hne.one _ _) hL hC
  · exact graph_diagonal_L70 hp t φ (hne.two _ _) hL hC

theorem diagonalLaw_uniform (i : UpIdx) : HasUniformMarginals (diagonalLaw hne i) := by
  intro v f
  rcases i with ⟨b,⟨t,φ⟩⟩
  cases b <;> rw [diagonalLaw,recordDiagonal,expect_emit]
  · exact PartV.graphLaw_vertex_uniform _ (hne.one _ _) _ _
  · exact PartV.graphLaw_vertex_uniform _ (hne.two _ _) _ _

end Sarkozy.RecordInduction.Production
