module

public import Supplement.PhysicalSelectedFiniteUpperMasks

/-! A lower bound for the nonempty finite-upper terms of each actual CP6 mean.
Exterior middle blocks use the retained matching increments. All other atoms
keep the signed Gram bracket in this comparison. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.FiniteUpper

open Filter Finset Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor Sarkozy.MainAnchor
  Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.Structured Sarkozy.TheoremC Sarkozy.BlockSpecPaper
  Sarkozy.RecordInduction.BlockClosing Sarkozy.PaperFrame Sarkozy.FourierArithmetic
  Sarkozy.Functional Sarkozy.Comparison Sarkozy.RecordExpansion Sarkozy.RecordInduction.Production
  Sarkozy.EnvelopeInputs Sarkozy.EnvelopeEnergiesPaper Sarkozy.BracketEnergy

set_option synthInstance.maxSize 1024
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024
set_option linter.constructorNameAsVariable false

def blockEmbedding (L : ℕ) : Blk ↪ ScaleAtom L :=
  ⟨fun b => .inl (.inr b),fun _ _ h => Sum.inr_injective (Sum.inl_injective h)⟩

/-- The fixed finite middle and upper block coordinates, excluding the initial
square-clique primes and stage-dependent tail. -/
noncomputable def blockSites (L : ℕ) := univ.map (blockEmbedding L)

theorem sites_subset_blocks (L : ℕ) : sites L ⊆ blockSites L := by
  classical
  intro a ha
  obtain ⟨u,_,rfl⟩ := mem_map.mp (show a ∈ univ.map (upperAtom L) from ha)
  exact mem_map.mpr ⟨u.2.val,mem_univ _,rfl⟩

theorem blockSites_card (L : ℕ) : (blockSites L).card = Fintype.card Blk := by
  rw [blockSites,card_map,card_univ]

attribute [local irreducible] blockSites sites marked

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  {I : PrefixFamily hW hMR hFour A} {G : Refinement I.toFamily} {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (prefixOnly G) d)

local notation "blocks" => paperAtomMap blockMap
local notation "Fₗ" => blockLift paperM0 blocks paperTail
local notation "AtomLaw" => TheoremCBlock.AtomMeasure paperM0 blocks paperTail

def side (left : Bool) : Channel := if left then .left else .right

/-- A retained word, evaluated on the very same lift as the full mean. At
unselected sites choose either the signed Gram bracket or its positive part. -/
noncomputable def retainedWord (positive left : Bool) (L : ℕ) (B : Finset ℤ) (f : ScaleAtom L → Bool) : ℝ :=
  diagonalIntegral (tensorLaw fun a =>
    if f a then retainedMeanIncrement H left L a
    else if positive then (productionData H).GB.N₀ L a else (productionData H).GB.N L a) (Fₗ L B)

/-- Simultaneous credit on all retained words with nonempty actual upper support. -/
noncomputable def retainedUpper (positive left : Bool) (L : ℕ) (B : Finset ℤ) :=
  ∑ f ∈ marked (blockSites L) (sites L),retainedWord H positive left L B f

private noncomputable def evaluate {X : Type} [Fintype X] (F : X → ℝ) : SlotMeasure X →ₗ[ℝ] ℝ where
  toFun K := diagonalIntegral K F
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem interval_pos (left : Bool) (L : ℕ) (a : ScaleAtom L) :
    reservedCut.Positive (intervalIncrement H left none L a) := by
  have h := retainedMean_facts H left L a
  have hp := h.2.1.add h.2.2
  rwa [add_sub_cancel] at hp

private theorem marked_eq {J : Type} [Fintype J] [DecidableEq J] {X : J → Type}
    [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)] (N Q M B : ∀ a,SlotMeasure (X a)) (s u : Finset J)
    (Z : SlotMeasure (∀ a,X a) →ₗ[ℝ] ℝ)
    (hM : ∀ a, N a + (if a ∈ s then Q a else 0) = M a)
    (hB : ∀ a, N a + (if a ∈ s \ u then Q a else 0) = B a) :
    Z (tensorLaw M) - Z (tensorLaw B) = ∑ f ∈ marked s u,Z (tensorLaw fun a => if f a then Q a else N a) := by
  have e := marked_expansion N Q s u Z
  rw [funext hM,funext hB] at e
  exact e

private theorem marked_eq_all {J : Type} [Fintype J] [DecidableEq J] {X : J → Type}
    [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)] (N Q M B : ∀ a,SlotMeasure (X a)) (u : Finset J)
    (Z : SlotMeasure (∀ a,X a) →ₗ[ℝ] ℝ) (hM : ∀ a, N a + Q a = M a)
    (hB : ∀ a, (if a ∈ u then N a else N a + Q a) = B a) :
    Z (tensorLaw M) - Z (tensorLaw B) = ∑ f ∈ marked univ u,Z (tensorLaw fun a => if f a then Q a else N a) := by
  apply marked_eq N Q M B univ u Z
  · intro a
    simpa only [mem_univ,ite_true] using hM a
  · intro a
    rw [←hB a]
    by_cases ha : a ∈ u <;> simp [ha]

/-- On each side, the nonempty upper part of the actual full tensor dominates
the whole selected subfamily at once, retaining all higher upper degrees. -/
theorem retainedUpper_le_changedMean (left : Bool) (L : ℕ) (B : Finset ℤ) :
    retainedUpper H false left L B ≤ changedEnergy H (side left) L B := by
  classical
  let N := (productionData H).GB.N L
  let Q := intervalIncrement H left none L
  let R := retainedMeanIncrement H left L
  let Z := evaluate (Fₗ L B)
  let v (f : ScaleAtom L → Bool) := diagonalIntegral (tensorLaw fun a => if f a then Q a else N a) (Fₗ L B)
  have fa (a) : N a + Q a = full H (side left) L a := by cases left <;> rfl
  have ba (a) : (if a ∈ sites L then N a else N a + Q a) = base H (side left) L a := by
    by_cases ha : a ∈ sites L <;>
      cases left <;> simp only [ha,side,Bool.false_eq_true,ite_false,ite_true,base] <;> rfl
  have expand := marked_eq_all (J:=ScaleAtom L) (X:=BlockFrame.BlockLabel paperM0 blocks paperTail L)
    N Q (full H (side left) L) (base H (side left) L) (sites L) Z fa ba
  have zv K : Z K = diagonalIntegral K (Fₗ L B) := rfl
  simp_rw [zv] at expand
  rw [changedEnergy,diagonalIntegral_sub,expand,retainedUpper]
  have pos (f : ScaleAtom L → Bool) : 0 ≤ v f := by
    exact Variance.energy_nonneg_of_positive (L:=fun a => if f a then Q a else N a) reservedCut (fun a => by
      cases hf : f a <;> simp only [Bool.false_eq_true,ite_false,ite_true]
      · exact ((productionData H).GB.bracket L a).left_positive
      · exact interval_pos H left L a) (Fₗ L B)
  change (∑ f ∈ marked (blockSites L) (sites L),retainedWord H false left L B f) ≤ ∑ f ∈ marked univ (sites L),v f
  apply le_trans (b:=∑ f ∈ marked (blockSites L) (sites L),v f)
  · apply sum_le_sum
    intro f _
    have ord := below_tensorLaw reservedCut
      (fun a => if f a then R a else N a) (fun a => if f a then Q a else N a)
      (fun a => by split <;> first | exact (retainedMean_facts H left L a).2.1 | exact ((productionData H).GB.bracket L a).left_positive)
      (fun a => by split <;> first | exact (retainedMean_facts H left L a).2.2 | exact below_refl _ _)
    have h := ord.form_le (barHalf (Fₗ L B))
    rw [form_barHalf_eq_diagonal,form_barHalf_eq_diagonal] at h
    exact h
  · apply sum_le_sum_of_subset_of_nonneg _ (fun f _ _ => pos f)
    intro f hf
    exact mem_marked.mpr ⟨fun a _ => mem_univ a,(mem_marked.mp hf).2⟩

end Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
